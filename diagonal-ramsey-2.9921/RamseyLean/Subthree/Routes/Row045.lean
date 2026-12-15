import Subthree.CheckedTree
import Subthree.Sides.Part283
import Subthree.Sides.Part284
import Subthree.Sides.Part285
import Subthree.Sides.Part286
import Subthree.Sides.Part297
import Subthree.Sides.Part298
import Subthree.Sides.Part299
import Subthree.Sides.Part300

/-! All 2353 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R045
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b3,9,4,-62,73058059,51410042138886⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨180,92,0,620⟩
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

def t23060 : Card gx false := ⟨Group297.side23060,Group297.side23060_sound⟩
def t21779 : Card gy true := ⟨Group283.side21779,Group283.side21779_sound⟩
def t23061 : Card gx false := ⟨Group297.side23061,Group297.side23061_sound⟩
def t21781 : Card gy true := ⟨Group283.side21781,Group283.side21781_sound⟩
def t21782 : Card gy true := ⟨Group283.side21782,Group283.side21782_sound⟩
def t21783 : Card gy true := ⟨Group283.side21783,Group283.side21783_sound⟩
def t23062 : Card gx false := ⟨Group297.side23062,Group297.side23062_sound⟩
def t21784 : Card gy true := ⟨Group283.side21784,Group283.side21784_sound⟩
def t23063 : Card gx false := ⟨Group297.side23063,Group297.side23063_sound⟩
def t23064 : Card gx false := ⟨Group297.side23064,Group297.side23064_sound⟩
def t23065 : Card gx false := ⟨Group297.side23065,Group297.side23065_sound⟩
def t21790 : Card gy true := ⟨Group283.side21790,Group283.side21790_sound⟩
def t21792 : Card gy true := ⟨Group283.side21792,Group283.side21792_sound⟩
def t21793 : Card gy true := ⟨Group283.side21793,Group283.side21793_sound⟩
def t21794 : Card gy true := ⟨Group283.side21794,Group283.side21794_sound⟩
def t23066 : Card gx false := ⟨Group297.side23066,Group297.side23066_sound⟩
def t23067 : Card gx false := ⟨Group298.side23067,Group298.side23067_sound⟩
def t23068 : Card gx false := ⟨Group298.side23068,Group298.side23068_sound⟩
def t23069 : Card gx false := ⟨Group298.side23069,Group298.side23069_sound⟩
def t23070 : Card gx false := ⟨Group298.side23070,Group298.side23070_sound⟩
def t23071 : Card gx false := ⟨Group298.side23071,Group298.side23071_sound⟩
def t23072 : Card gx false := ⟨Group298.side23072,Group298.side23072_sound⟩
def t23073 : Card gx false := ⟨Group298.side23073,Group298.side23073_sound⟩
def t21987 : Card gy true := ⟨Group285.side21987,Group285.side21987_sound⟩
def t21988 : Card gy true := ⟨Group285.side21988,Group285.side21988_sound⟩
def t23074 : Card gx false := ⟨Group298.side23074,Group298.side23074_sound⟩
def t23075 : Card gx false := ⟨Group298.side23075,Group298.side23075_sound⟩
def t23076 : Card gx false := ⟨Group298.side23076,Group298.side23076_sound⟩
def t23077 : Card gx false := ⟨Group298.side23077,Group298.side23077_sound⟩
def t23078 : Card gx false := ⟨Group298.side23078,Group298.side23078_sound⟩
def t23079 : Card gx false := ⟨Group298.side23079,Group298.side23079_sound⟩
def t23080 : Card gx false := ⟨Group298.side23080,Group298.side23080_sound⟩
def t23081 : Card gx false := ⟨Group298.side23081,Group298.side23081_sound⟩
def t23082 : Card gx false := ⟨Group298.side23082,Group298.side23082_sound⟩
def t21797 : Card gy true := ⟨Group283.side21797,Group283.side21797_sound⟩
def t21798 : Card gy true := ⟨Group283.side21798,Group283.side21798_sound⟩
def t21799 : Card gy true := ⟨Group283.side21799,Group283.side21799_sound⟩
def t21800 : Card gy true := ⟨Group283.side21800,Group283.side21800_sound⟩
def t21801 : Card gy true := ⟨Group283.side21801,Group283.side21801_sound⟩
def t22170 : Card gy true := ⟨Group286.side22170,Group286.side22170_sound⟩
def t22171 : Card gy true := ⟨Group286.side22171,Group286.side22171_sound⟩
def t22198 : Card gy true := ⟨Group286.side22198,Group286.side22198_sound⟩
def t23083 : Card gx false := ⟨Group298.side23083,Group298.side23083_sound⟩
def t22199 : Card gy true := ⟨Group286.side22199,Group286.side22199_sound⟩
def t23084 : Card gx false := ⟨Group298.side23084,Group298.side23084_sound⟩
def t23085 : Card gx false := ⟨Group298.side23085,Group298.side23085_sound⟩
def t23086 : Card gx false := ⟨Group298.side23086,Group298.side23086_sound⟩
def t23087 : Card gx false := ⟨Group298.side23087,Group298.side23087_sound⟩
def t23088 : Card gx false := ⟨Group298.side23088,Group298.side23088_sound⟩
def t23089 : Card gx false := ⟨Group298.side23089,Group298.side23089_sound⟩
def t23090 : Card gx false := ⟨Group298.side23090,Group298.side23090_sound⟩
def t23091 : Card gx false := ⟨Group298.side23091,Group298.side23091_sound⟩
def t23092 : Card gx false := ⟨Group298.side23092,Group298.side23092_sound⟩
def t23093 : Card gx false := ⟨Group298.side23093,Group298.side23093_sound⟩
def t23094 : Card gx false := ⟨Group298.side23094,Group298.side23094_sound⟩
def t23095 : Card gx false := ⟨Group298.side23095,Group298.side23095_sound⟩
def t23096 : Card gx false := ⟨Group298.side23096,Group298.side23096_sound⟩
def t23097 : Card gx false := ⟨Group298.side23097,Group298.side23097_sound⟩
def t23098 : Card gx false := ⟨Group298.side23098,Group298.side23098_sound⟩
def t23099 : Card gx false := ⟨Group298.side23099,Group298.side23099_sound⟩
def t23100 : Card gx false := ⟨Group298.side23100,Group298.side23100_sound⟩
def t23101 : Card gx false := ⟨Group298.side23101,Group298.side23101_sound⟩
def t23102 : Card gx false := ⟨Group298.side23102,Group298.side23102_sound⟩
def t23103 : Card gx false := ⟨Group298.side23103,Group298.side23103_sound⟩
def t23104 : Card gx false := ⟨Group298.side23104,Group298.side23104_sound⟩
def t23105 : Card gx false := ⟨Group298.side23105,Group298.side23105_sound⟩
def t23106 : Card gx false := ⟨Group298.side23106,Group298.side23106_sound⟩
def t23107 : Card gx false := ⟨Group298.side23107,Group298.side23107_sound⟩
def t23108 : Card gx false := ⟨Group298.side23108,Group298.side23108_sound⟩
def t23109 : Card gx false := ⟨Group298.side23109,Group298.side23109_sound⟩
def t23110 : Card gx false := ⟨Group298.side23110,Group298.side23110_sound⟩
def t23111 : Card gx false := ⟨Group298.side23111,Group298.side23111_sound⟩
def t23112 : Card gx false := ⟨Group298.side23112,Group298.side23112_sound⟩
def t23113 : Card gx false := ⟨Group298.side23113,Group298.side23113_sound⟩
def t23114 : Card gx false := ⟨Group298.side23114,Group298.side23114_sound⟩
def t23115 : Card gx false := ⟨Group298.side23115,Group298.side23115_sound⟩
def t23116 : Card gx false := ⟨Group298.side23116,Group298.side23116_sound⟩
def t23117 : Card gx false := ⟨Group298.side23117,Group298.side23117_sound⟩
def t23118 : Card gx false := ⟨Group298.side23118,Group298.side23118_sound⟩
def t23119 : Card gx false := ⟨Group298.side23119,Group298.side23119_sound⟩
def t23120 : Card gx false := ⟨Group298.side23120,Group298.side23120_sound⟩
def t23121 : Card gx false := ⟨Group298.side23121,Group298.side23121_sound⟩
def t23122 : Card gx false := ⟨Group298.side23122,Group298.side23122_sound⟩
def t23123 : Card gx false := ⟨Group298.side23123,Group298.side23123_sound⟩
def t23124 : Card gx false := ⟨Group298.side23124,Group298.side23124_sound⟩
def t23125 : Card gx false := ⟨Group298.side23125,Group298.side23125_sound⟩
def t23126 : Card gx false := ⟨Group298.side23126,Group298.side23126_sound⟩
def t23127 : Card gx false := ⟨Group298.side23127,Group298.side23127_sound⟩
def t23128 : Card gx false := ⟨Group298.side23128,Group298.side23128_sound⟩
def t23129 : Card gx false := ⟨Group298.side23129,Group298.side23129_sound⟩
def t23130 : Card gx false := ⟨Group298.side23130,Group298.side23130_sound⟩
def t23131 : Card gx false := ⟨Group298.side23131,Group298.side23131_sound⟩
def t23132 : Card gx false := ⟨Group298.side23132,Group298.side23132_sound⟩
def t23133 : Card gx false := ⟨Group298.side23133,Group298.side23133_sound⟩
def t23134 : Card gx false := ⟨Group298.side23134,Group298.side23134_sound⟩
def t23135 : Card gx false := ⟨Group298.side23135,Group298.side23135_sound⟩
def t23136 : Card gx false := ⟨Group298.side23136,Group298.side23136_sound⟩
def t23137 : Card gx false := ⟨Group298.side23137,Group298.side23137_sound⟩
def t23138 : Card gx false := ⟨Group298.side23138,Group298.side23138_sound⟩
def t23139 : Card gx false := ⟨Group298.side23139,Group298.side23139_sound⟩
def t23140 : Card gx false := ⟨Group298.side23140,Group298.side23140_sound⟩
def t23141 : Card gx false := ⟨Group298.side23141,Group298.side23141_sound⟩
def t23142 : Card gx false := ⟨Group298.side23142,Group298.side23142_sound⟩
def t23143 : Card gx false := ⟨Group298.side23143,Group298.side23143_sound⟩
def t23144 : Card gx false := ⟨Group298.side23144,Group298.side23144_sound⟩
def t23145 : Card gx false := ⟨Group298.side23145,Group298.side23145_sound⟩
def t23146 : Card gx false := ⟨Group298.side23146,Group298.side23146_sound⟩
def t23147 : Card gx false := ⟨Group298.side23147,Group298.side23147_sound⟩
def t23148 : Card gx false := ⟨Group298.side23148,Group298.side23148_sound⟩
def t23149 : Card gx false := ⟨Group298.side23149,Group298.side23149_sound⟩
def t23150 : Card gx false := ⟨Group298.side23150,Group298.side23150_sound⟩
def t23151 : Card gx false := ⟨Group298.side23151,Group298.side23151_sound⟩
def t23152 : Card gx false := ⟨Group298.side23152,Group298.side23152_sound⟩
def t23153 : Card gx false := ⟨Group298.side23153,Group298.side23153_sound⟩
def t23154 : Card gx false := ⟨Group298.side23154,Group298.side23154_sound⟩
def t23155 : Card gx false := ⟨Group298.side23155,Group298.side23155_sound⟩
def t23156 : Card gx false := ⟨Group298.side23156,Group298.side23156_sound⟩
def t23157 : Card gx false := ⟨Group298.side23157,Group298.side23157_sound⟩
def t23158 : Card gx false := ⟨Group298.side23158,Group298.side23158_sound⟩
def t23159 : Card gx false := ⟨Group298.side23159,Group298.side23159_sound⟩
def t23160 : Card gx false := ⟨Group298.side23160,Group298.side23160_sound⟩
def t23161 : Card gx false := ⟨Group298.side23161,Group298.side23161_sound⟩
def t23162 : Card gx false := ⟨Group298.side23162,Group298.side23162_sound⟩
def t23163 : Card gx false := ⟨Group298.side23163,Group298.side23163_sound⟩
def t23164 : Card gx false := ⟨Group298.side23164,Group298.side23164_sound⟩
def t23165 : Card gx false := ⟨Group298.side23165,Group298.side23165_sound⟩
def t23166 : Card gx false := ⟨Group298.side23166,Group298.side23166_sound⟩
def t23167 : Card gx false := ⟨Group298.side23167,Group298.side23167_sound⟩
def t23168 : Card gx false := ⟨Group298.side23168,Group298.side23168_sound⟩
def t23169 : Card gx false := ⟨Group298.side23169,Group298.side23169_sound⟩
def t23170 : Card gx false := ⟨Group298.side23170,Group298.side23170_sound⟩
def t23171 : Card gx false := ⟨Group298.side23171,Group298.side23171_sound⟩
def t23172 : Card gx false := ⟨Group298.side23172,Group298.side23172_sound⟩
def t23173 : Card gx false := ⟨Group298.side23173,Group298.side23173_sound⟩
def t23174 : Card gx false := ⟨Group298.side23174,Group298.side23174_sound⟩
def t23175 : Card gx false := ⟨Group298.side23175,Group298.side23175_sound⟩
def t23176 : Card gx false := ⟨Group298.side23176,Group298.side23176_sound⟩
def t23177 : Card gx false := ⟨Group298.side23177,Group298.side23177_sound⟩
def t23178 : Card gx false := ⟨Group298.side23178,Group298.side23178_sound⟩
def t23179 : Card gx false := ⟨Group298.side23179,Group298.side23179_sound⟩
def t23180 : Card gx false := ⟨Group298.side23180,Group298.side23180_sound⟩
def t23181 : Card gx false := ⟨Group298.side23181,Group298.side23181_sound⟩
def t23182 : Card gx false := ⟨Group298.side23182,Group298.side23182_sound⟩
def t23183 : Card gx false := ⟨Group298.side23183,Group298.side23183_sound⟩
def t23184 : Card gx false := ⟨Group298.side23184,Group298.side23184_sound⟩
def t23185 : Card gx false := ⟨Group298.side23185,Group298.side23185_sound⟩
def t23186 : Card gx false := ⟨Group298.side23186,Group298.side23186_sound⟩
def t21844 : Card gy true := ⟨Group283.side21844,Group283.side21844_sound⟩
def t23187 : Card gx false := ⟨Group298.side23187,Group298.side23187_sound⟩
def t23188 : Card gx false := ⟨Group298.side23188,Group298.side23188_sound⟩
def t23189 : Card gx false := ⟨Group298.side23189,Group298.side23189_sound⟩
def t23190 : Card gx false := ⟨Group298.side23190,Group298.side23190_sound⟩
def t23191 : Card gx false := ⟨Group298.side23191,Group298.side23191_sound⟩
def t23192 : Card gx false := ⟨Group298.side23192,Group298.side23192_sound⟩
def t23193 : Card gx false := ⟨Group298.side23193,Group298.side23193_sound⟩
def t23194 : Card gx false := ⟨Group298.side23194,Group298.side23194_sound⟩
def t23195 : Card gx false := ⟨Group298.side23195,Group298.side23195_sound⟩
def t23196 : Card gx false := ⟨Group298.side23196,Group298.side23196_sound⟩
def t23197 : Card gx false := ⟨Group298.side23197,Group298.side23197_sound⟩
def t23198 : Card gx false := ⟨Group298.side23198,Group298.side23198_sound⟩
def t23199 : Card gx false := ⟨Group298.side23199,Group298.side23199_sound⟩
def t23200 : Card gx false := ⟨Group298.side23200,Group298.side23200_sound⟩
def t23201 : Card gx false := ⟨Group298.side23201,Group298.side23201_sound⟩
def t23202 : Card gx false := ⟨Group298.side23202,Group298.side23202_sound⟩
def t23203 : Card gx false := ⟨Group298.side23203,Group298.side23203_sound⟩
def t23204 : Card gx false := ⟨Group298.side23204,Group298.side23204_sound⟩
def t23205 : Card gx false := ⟨Group298.side23205,Group298.side23205_sound⟩
def t23206 : Card gx false := ⟨Group298.side23206,Group298.side23206_sound⟩
def t23207 : Card gx false := ⟨Group298.side23207,Group298.side23207_sound⟩
def t23208 : Card gx false := ⟨Group298.side23208,Group298.side23208_sound⟩
def t23209 : Card gx false := ⟨Group298.side23209,Group298.side23209_sound⟩
def t23210 : Card gx false := ⟨Group298.side23210,Group298.side23210_sound⟩
def t23211 : Card gx false := ⟨Group298.side23211,Group298.side23211_sound⟩
def t23212 : Card gx false := ⟨Group298.side23212,Group298.side23212_sound⟩
def t23213 : Card gx false := ⟨Group298.side23213,Group298.side23213_sound⟩
def t23214 : Card gx false := ⟨Group298.side23214,Group298.side23214_sound⟩
def t23215 : Card gx false := ⟨Group298.side23215,Group298.side23215_sound⟩
def t23216 : Card gx false := ⟨Group298.side23216,Group298.side23216_sound⟩
def t23217 : Card gx false := ⟨Group298.side23217,Group298.side23217_sound⟩
def t23218 : Card gx false := ⟨Group298.side23218,Group298.side23218_sound⟩
def t23219 : Card gx false := ⟨Group298.side23219,Group298.side23219_sound⟩
def t23220 : Card gx false := ⟨Group298.side23220,Group298.side23220_sound⟩
def t23221 : Card gx false := ⟨Group298.side23221,Group298.side23221_sound⟩
def t23222 : Card gx false := ⟨Group298.side23222,Group298.side23222_sound⟩
def t23223 : Card gx false := ⟨Group298.side23223,Group298.side23223_sound⟩
def t23224 : Card gx false := ⟨Group298.side23224,Group298.side23224_sound⟩
def t23225 : Card gx false := ⟨Group298.side23225,Group298.side23225_sound⟩
def t23226 : Card gx false := ⟨Group298.side23226,Group298.side23226_sound⟩
def t23227 : Card gx false := ⟨Group298.side23227,Group298.side23227_sound⟩
def t23228 : Card gx false := ⟨Group298.side23228,Group298.side23228_sound⟩
def t23229 : Card gx false := ⟨Group298.side23229,Group298.side23229_sound⟩
def t23230 : Card gx false := ⟨Group298.side23230,Group298.side23230_sound⟩
def t23231 : Card gx false := ⟨Group298.side23231,Group298.side23231_sound⟩
def t23232 : Card gx false := ⟨Group298.side23232,Group298.side23232_sound⟩
def t23233 : Card gx false := ⟨Group298.side23233,Group298.side23233_sound⟩
def t23234 : Card gx false := ⟨Group298.side23234,Group298.side23234_sound⟩
def t23235 : Card gx false := ⟨Group298.side23235,Group298.side23235_sound⟩
def t23236 : Card gx false := ⟨Group298.side23236,Group298.side23236_sound⟩
def t23237 : Card gx false := ⟨Group298.side23237,Group298.side23237_sound⟩
def t23238 : Card gx false := ⟨Group298.side23238,Group298.side23238_sound⟩
def t23239 : Card gx false := ⟨Group298.side23239,Group298.side23239_sound⟩
def t21823 : Card gy true := ⟨Group283.side21823,Group283.side21823_sound⟩
def t21824 : Card gy true := ⟨Group283.side21824,Group283.side21824_sound⟩
def t23240 : Card gx false := ⟨Group298.side23240,Group298.side23240_sound⟩
def t23241 : Card gx false := ⟨Group298.side23241,Group298.side23241_sound⟩
def t23242 : Card gx false := ⟨Group298.side23242,Group298.side23242_sound⟩
def t23243 : Card gx false := ⟨Group298.side23243,Group298.side23243_sound⟩
def t23244 : Card gx false := ⟨Group298.side23244,Group298.side23244_sound⟩
def t23245 : Card gx false := ⟨Group298.side23245,Group298.side23245_sound⟩
def t23246 : Card gx false := ⟨Group298.side23246,Group298.side23246_sound⟩
def t21889 : Card gy true := ⟨Group284.side21889,Group284.side21889_sound⟩
def t21890 : Card gy true := ⟨Group284.side21890,Group284.side21890_sound⟩
def t23247 : Card gx false := ⟨Group298.side23247,Group298.side23247_sound⟩
def t23248 : Card gx false := ⟨Group298.side23248,Group298.side23248_sound⟩
def t23249 : Card gx false := ⟨Group298.side23249,Group298.side23249_sound⟩
def t23250 : Card gx false := ⟨Group298.side23250,Group298.side23250_sound⟩
def t23251 : Card gx false := ⟨Group298.side23251,Group298.side23251_sound⟩
def t23252 : Card gx false := ⟨Group298.side23252,Group298.side23252_sound⟩
def t23253 : Card gx false := ⟨Group298.side23253,Group298.side23253_sound⟩
def t23254 : Card gx false := ⟨Group298.side23254,Group298.side23254_sound⟩
def t23255 : Card gx false := ⟨Group298.side23255,Group298.side23255_sound⟩
def t23256 : Card gx false := ⟨Group298.side23256,Group298.side23256_sound⟩
def t23257 : Card gx false := ⟨Group298.side23257,Group298.side23257_sound⟩
def t23258 : Card gx false := ⟨Group298.side23258,Group298.side23258_sound⟩
def t23259 : Card gx false := ⟨Group298.side23259,Group298.side23259_sound⟩
def t23260 : Card gx false := ⟨Group298.side23260,Group298.side23260_sound⟩
def t23261 : Card gx false := ⟨Group298.side23261,Group298.side23261_sound⟩
def t23262 : Card gx false := ⟨Group298.side23262,Group298.side23262_sound⟩
def t23263 : Card gx false := ⟨Group298.side23263,Group298.side23263_sound⟩
def t23264 : Card gx false := ⟨Group298.side23264,Group298.side23264_sound⟩
def t23265 : Card gx false := ⟨Group298.side23265,Group298.side23265_sound⟩
def t23266 : Card gx false := ⟨Group298.side23266,Group298.side23266_sound⟩
def t23267 : Card gx false := ⟨Group298.side23267,Group298.side23267_sound⟩
def t23268 : Card gx false := ⟨Group298.side23268,Group298.side23268_sound⟩
def t23269 : Card gx false := ⟨Group298.side23269,Group298.side23269_sound⟩
def t23270 : Card gx false := ⟨Group298.side23270,Group298.side23270_sound⟩
def t23271 : Card gx false := ⟨Group298.side23271,Group298.side23271_sound⟩
def t23272 : Card gx false := ⟨Group298.side23272,Group298.side23272_sound⟩
def t23273 : Card gx false := ⟨Group298.side23273,Group298.side23273_sound⟩
def t23274 : Card gx false := ⟨Group298.side23274,Group298.side23274_sound⟩
def t23275 : Card gx false := ⟨Group298.side23275,Group298.side23275_sound⟩
def t23276 : Card gx false := ⟨Group298.side23276,Group298.side23276_sound⟩
def t23277 : Card gx false := ⟨Group298.side23277,Group298.side23277_sound⟩
def t23278 : Card gx false := ⟨Group298.side23278,Group298.side23278_sound⟩
def t23279 : Card gx false := ⟨Group298.side23279,Group298.side23279_sound⟩
def t23280 : Card gx false := ⟨Group298.side23280,Group298.side23280_sound⟩
def t23281 : Card gx false := ⟨Group298.side23281,Group298.side23281_sound⟩
def t23282 : Card gx false := ⟨Group298.side23282,Group298.side23282_sound⟩
def t23283 : Card gx false := ⟨Group298.side23283,Group298.side23283_sound⟩
def t23284 : Card gx false := ⟨Group298.side23284,Group298.side23284_sound⟩
def t23285 : Card gx false := ⟨Group298.side23285,Group298.side23285_sound⟩
def t23286 : Card gx false := ⟨Group298.side23286,Group298.side23286_sound⟩
def t23287 : Card gx false := ⟨Group298.side23287,Group298.side23287_sound⟩
def t23288 : Card gx false := ⟨Group298.side23288,Group298.side23288_sound⟩
def t23289 : Card gx false := ⟨Group298.side23289,Group298.side23289_sound⟩
def t23290 : Card gx false := ⟨Group298.side23290,Group298.side23290_sound⟩
def t23291 : Card gx false := ⟨Group298.side23291,Group298.side23291_sound⟩
def t23292 : Card gx false := ⟨Group298.side23292,Group298.side23292_sound⟩
def t23293 : Card gx false := ⟨Group298.side23293,Group298.side23293_sound⟩
def t23294 : Card gx false := ⟨Group298.side23294,Group298.side23294_sound⟩
def t23295 : Card gx false := ⟨Group298.side23295,Group298.side23295_sound⟩
def t23296 : Card gx false := ⟨Group298.side23296,Group298.side23296_sound⟩
def t23297 : Card gx false := ⟨Group298.side23297,Group298.side23297_sound⟩
def t23298 : Card gx false := ⟨Group298.side23298,Group298.side23298_sound⟩
def t23299 : Card gx false := ⟨Group298.side23299,Group298.side23299_sound⟩
def t23300 : Card gx false := ⟨Group298.side23300,Group298.side23300_sound⟩
def t23301 : Card gx false := ⟨Group298.side23301,Group298.side23301_sound⟩
def t23302 : Card gx false := ⟨Group298.side23302,Group298.side23302_sound⟩
def t23303 : Card gx false := ⟨Group298.side23303,Group298.side23303_sound⟩
def t23304 : Card gx false := ⟨Group298.side23304,Group298.side23304_sound⟩
def t23305 : Card gx false := ⟨Group298.side23305,Group298.side23305_sound⟩
def t23306 : Card gx false := ⟨Group298.side23306,Group298.side23306_sound⟩
def t23307 : Card gx false := ⟨Group298.side23307,Group298.side23307_sound⟩
def t23308 : Card gx false := ⟨Group298.side23308,Group298.side23308_sound⟩
def t23309 : Card gx false := ⟨Group298.side23309,Group298.side23309_sound⟩
def t23310 : Card gx false := ⟨Group298.side23310,Group298.side23310_sound⟩
def t23311 : Card gx false := ⟨Group299.side23311,Group299.side23311_sound⟩
def t23312 : Card gx false := ⟨Group299.side23312,Group299.side23312_sound⟩
def t23313 : Card gx false := ⟨Group299.side23313,Group299.side23313_sound⟩
def t23314 : Card gx false := ⟨Group299.side23314,Group299.side23314_sound⟩
def t23315 : Card gx false := ⟨Group299.side23315,Group299.side23315_sound⟩
def t23316 : Card gx false := ⟨Group299.side23316,Group299.side23316_sound⟩
def t23317 : Card gx false := ⟨Group299.side23317,Group299.side23317_sound⟩
def t23318 : Card gx false := ⟨Group299.side23318,Group299.side23318_sound⟩
def t23319 : Card gx false := ⟨Group299.side23319,Group299.side23319_sound⟩
def t23320 : Card gx false := ⟨Group299.side23320,Group299.side23320_sound⟩
def t23321 : Card gx false := ⟨Group299.side23321,Group299.side23321_sound⟩
def t23322 : Card gx false := ⟨Group299.side23322,Group299.side23322_sound⟩
def t23323 : Card gx false := ⟨Group299.side23323,Group299.side23323_sound⟩
def t23324 : Card gx false := ⟨Group299.side23324,Group299.side23324_sound⟩
def t23325 : Card gx false := ⟨Group299.side23325,Group299.side23325_sound⟩
def t23326 : Card gx false := ⟨Group299.side23326,Group299.side23326_sound⟩
def t23327 : Card gx false := ⟨Group299.side23327,Group299.side23327_sound⟩
def t23328 : Card gx false := ⟨Group299.side23328,Group299.side23328_sound⟩
def t23329 : Card gx false := ⟨Group299.side23329,Group299.side23329_sound⟩
def t23330 : Card gx false := ⟨Group299.side23330,Group299.side23330_sound⟩
def t23331 : Card gx false := ⟨Group299.side23331,Group299.side23331_sound⟩
def t23332 : Card gx false := ⟨Group299.side23332,Group299.side23332_sound⟩
def t23333 : Card gx false := ⟨Group299.side23333,Group299.side23333_sound⟩
def t23334 : Card gx false := ⟨Group299.side23334,Group299.side23334_sound⟩
def t23335 : Card gx false := ⟨Group299.side23335,Group299.side23335_sound⟩
def t23336 : Card gx false := ⟨Group299.side23336,Group299.side23336_sound⟩
def t23337 : Card gx false := ⟨Group299.side23337,Group299.side23337_sound⟩
def t23338 : Card gx false := ⟨Group299.side23338,Group299.side23338_sound⟩
def t23339 : Card gx false := ⟨Group299.side23339,Group299.side23339_sound⟩
def t23340 : Card gx false := ⟨Group299.side23340,Group299.side23340_sound⟩
def t23341 : Card gx false := ⟨Group299.side23341,Group299.side23341_sound⟩
def t23342 : Card gx false := ⟨Group299.side23342,Group299.side23342_sound⟩
def t23343 : Card gx false := ⟨Group299.side23343,Group299.side23343_sound⟩
def t23344 : Card gx false := ⟨Group299.side23344,Group299.side23344_sound⟩
def t23345 : Card gx false := ⟨Group299.side23345,Group299.side23345_sound⟩
def t23346 : Card gx false := ⟨Group299.side23346,Group299.side23346_sound⟩
def t23347 : Card gx false := ⟨Group299.side23347,Group299.side23347_sound⟩
def t23348 : Card gx false := ⟨Group299.side23348,Group299.side23348_sound⟩
def t23349 : Card gx false := ⟨Group299.side23349,Group299.side23349_sound⟩
def t23350 : Card gx false := ⟨Group299.side23350,Group299.side23350_sound⟩
def t23351 : Card gx false := ⟨Group299.side23351,Group299.side23351_sound⟩
def t23352 : Card gx false := ⟨Group299.side23352,Group299.side23352_sound⟩
def t23353 : Card gx false := ⟨Group299.side23353,Group299.side23353_sound⟩
def t23354 : Card gx false := ⟨Group299.side23354,Group299.side23354_sound⟩
def t23355 : Card gx false := ⟨Group299.side23355,Group299.side23355_sound⟩
def t23356 : Card gx false := ⟨Group299.side23356,Group299.side23356_sound⟩
def t23357 : Card gx false := ⟨Group299.side23357,Group299.side23357_sound⟩
def t23358 : Card gx false := ⟨Group299.side23358,Group299.side23358_sound⟩
def t23359 : Card gx false := ⟨Group299.side23359,Group299.side23359_sound⟩
def t23360 : Card gx false := ⟨Group299.side23360,Group299.side23360_sound⟩
def t23361 : Card gx false := ⟨Group299.side23361,Group299.side23361_sound⟩
def t23362 : Card gx false := ⟨Group299.side23362,Group299.side23362_sound⟩
def t23363 : Card gx false := ⟨Group299.side23363,Group299.side23363_sound⟩
def t23364 : Card gx false := ⟨Group299.side23364,Group299.side23364_sound⟩
def t23365 : Card gx false := ⟨Group299.side23365,Group299.side23365_sound⟩
def t23366 : Card gx false := ⟨Group299.side23366,Group299.side23366_sound⟩
def t23367 : Card gx false := ⟨Group299.side23367,Group299.side23367_sound⟩
def t23368 : Card gx false := ⟨Group299.side23368,Group299.side23368_sound⟩
def t23369 : Card gx false := ⟨Group299.side23369,Group299.side23369_sound⟩
def t23370 : Card gx false := ⟨Group299.side23370,Group299.side23370_sound⟩
def t23371 : Card gx false := ⟨Group299.side23371,Group299.side23371_sound⟩
def t23372 : Card gx false := ⟨Group299.side23372,Group299.side23372_sound⟩
def t23373 : Card gx false := ⟨Group299.side23373,Group299.side23373_sound⟩
def t23374 : Card gx false := ⟨Group299.side23374,Group299.side23374_sound⟩
def t23375 : Card gx false := ⟨Group299.side23375,Group299.side23375_sound⟩
def t23376 : Card gx false := ⟨Group299.side23376,Group299.side23376_sound⟩
def t23377 : Card gx false := ⟨Group299.side23377,Group299.side23377_sound⟩
def t23378 : Card gx false := ⟨Group299.side23378,Group299.side23378_sound⟩
def t23379 : Card gx false := ⟨Group299.side23379,Group299.side23379_sound⟩
def t23380 : Card gx false := ⟨Group299.side23380,Group299.side23380_sound⟩
def t23381 : Card gx false := ⟨Group299.side23381,Group299.side23381_sound⟩
def t23382 : Card gx false := ⟨Group299.side23382,Group299.side23382_sound⟩
def t23383 : Card gx false := ⟨Group299.side23383,Group299.side23383_sound⟩
def t23384 : Card gx false := ⟨Group299.side23384,Group299.side23384_sound⟩
def t23385 : Card gx false := ⟨Group299.side23385,Group299.side23385_sound⟩
def t23386 : Card gx false := ⟨Group299.side23386,Group299.side23386_sound⟩
def t23387 : Card gx false := ⟨Group299.side23387,Group299.side23387_sound⟩
def t23388 : Card gx false := ⟨Group299.side23388,Group299.side23388_sound⟩
def t23389 : Card gx false := ⟨Group299.side23389,Group299.side23389_sound⟩
def t23390 : Card gx false := ⟨Group299.side23390,Group299.side23390_sound⟩
def t21933 : Card gy true := ⟨Group284.side21933,Group284.side21933_sound⟩
def t21934 : Card gy true := ⟨Group284.side21934,Group284.side21934_sound⟩
def t23391 : Card gx false := ⟨Group299.side23391,Group299.side23391_sound⟩
def t23392 : Card gx false := ⟨Group299.side23392,Group299.side23392_sound⟩
def t23393 : Card gx false := ⟨Group299.side23393,Group299.side23393_sound⟩
def t23394 : Card gx false := ⟨Group299.side23394,Group299.side23394_sound⟩
def t23395 : Card gx false := ⟨Group299.side23395,Group299.side23395_sound⟩
def t23396 : Card gx false := ⟨Group299.side23396,Group299.side23396_sound⟩
def t23397 : Card gx false := ⟨Group299.side23397,Group299.side23397_sound⟩
def t23398 : Card gx false := ⟨Group299.side23398,Group299.side23398_sound⟩
def t23399 : Card gx false := ⟨Group299.side23399,Group299.side23399_sound⟩
def t23400 : Card gx false := ⟨Group299.side23400,Group299.side23400_sound⟩
def t23401 : Card gx false := ⟨Group299.side23401,Group299.side23401_sound⟩
def t23402 : Card gx false := ⟨Group299.side23402,Group299.side23402_sound⟩
def t23403 : Card gx false := ⟨Group299.side23403,Group299.side23403_sound⟩
def t23404 : Card gy true := ⟨Group299.side23404,Group299.side23404_sound⟩
def t23405 : Card gy true := ⟨Group299.side23405,Group299.side23405_sound⟩
def t23406 : Card gx false := ⟨Group299.side23406,Group299.side23406_sound⟩
def t23407 : Card gx false := ⟨Group299.side23407,Group299.side23407_sound⟩
def t23408 : Card gx false := ⟨Group299.side23408,Group299.side23408_sound⟩
def t23409 : Card gx false := ⟨Group299.side23409,Group299.side23409_sound⟩
def t22145 : Card gy true := ⟨Group286.side22145,Group286.side22145_sound⟩
def t22146 : Card gy true := ⟨Group286.side22146,Group286.side22146_sound⟩
def t23410 : Card gx false := ⟨Group299.side23410,Group299.side23410_sound⟩
def t23411 : Card gx false := ⟨Group299.side23411,Group299.side23411_sound⟩
def t23412 : Card gx false := ⟨Group299.side23412,Group299.side23412_sound⟩
def t23413 : Card gx false := ⟨Group299.side23413,Group299.side23413_sound⟩
def t23414 : Card gx false := ⟨Group299.side23414,Group299.side23414_sound⟩
def t23415 : Card gx false := ⟨Group299.side23415,Group299.side23415_sound⟩
def t23416 : Card gx false := ⟨Group299.side23416,Group299.side23416_sound⟩
def t23417 : Card gx false := ⟨Group299.side23417,Group299.side23417_sound⟩
def t23418 : Card gx false := ⟨Group299.side23418,Group299.side23418_sound⟩
def t23419 : Card gx false := ⟨Group299.side23419,Group299.side23419_sound⟩
def t23420 : Card gx false := ⟨Group299.side23420,Group299.side23420_sound⟩
def t23421 : Card gx false := ⟨Group299.side23421,Group299.side23421_sound⟩
def t23422 : Card gx false := ⟨Group299.side23422,Group299.side23422_sound⟩
def t23423 : Card gx false := ⟨Group299.side23423,Group299.side23423_sound⟩
def t23424 : Card gx false := ⟨Group299.side23424,Group299.side23424_sound⟩
def t23425 : Card gx false := ⟨Group299.side23425,Group299.side23425_sound⟩
def t23426 : Card gx false := ⟨Group299.side23426,Group299.side23426_sound⟩
def t23427 : Card gx false := ⟨Group299.side23427,Group299.side23427_sound⟩
def t23428 : Card gx false := ⟨Group299.side23428,Group299.side23428_sound⟩
def t23429 : Card gx false := ⟨Group299.side23429,Group299.side23429_sound⟩
def t23430 : Card gx false := ⟨Group299.side23430,Group299.side23430_sound⟩
def t23431 : Card gx false := ⟨Group299.side23431,Group299.side23431_sound⟩
def t23432 : Card gx false := ⟨Group299.side23432,Group299.side23432_sound⟩
def t23433 : Card gx false := ⟨Group299.side23433,Group299.side23433_sound⟩
def t23434 : Card gx false := ⟨Group299.side23434,Group299.side23434_sound⟩
def t23435 : Card gx false := ⟨Group299.side23435,Group299.side23435_sound⟩
def t23436 : Card gx false := ⟨Group299.side23436,Group299.side23436_sound⟩
def t23437 : Card gx false := ⟨Group299.side23437,Group299.side23437_sound⟩
def t23438 : Card gx false := ⟨Group299.side23438,Group299.side23438_sound⟩
def t23439 : Card gx false := ⟨Group299.side23439,Group299.side23439_sound⟩
def t23440 : Card gx false := ⟨Group299.side23440,Group299.side23440_sound⟩
def t23441 : Card gx false := ⟨Group299.side23441,Group299.side23441_sound⟩
def t23442 : Card gx false := ⟨Group299.side23442,Group299.side23442_sound⟩
def t23443 : Card gx false := ⟨Group299.side23443,Group299.side23443_sound⟩
def t23444 : Card gx false := ⟨Group299.side23444,Group299.side23444_sound⟩
def t23445 : Card gx false := ⟨Group299.side23445,Group299.side23445_sound⟩
def t23446 : Card gx false := ⟨Group299.side23446,Group299.side23446_sound⟩
def t23447 : Card gx false := ⟨Group299.side23447,Group299.side23447_sound⟩
def t23448 : Card gx false := ⟨Group299.side23448,Group299.side23448_sound⟩
def t23449 : Card gx false := ⟨Group299.side23449,Group299.side23449_sound⟩
def t23450 : Card gx false := ⟨Group299.side23450,Group299.side23450_sound⟩
def t23451 : Card gx false := ⟨Group299.side23451,Group299.side23451_sound⟩
def t23452 : Card gx false := ⟨Group299.side23452,Group299.side23452_sound⟩
def t23453 : Card gx false := ⟨Group299.side23453,Group299.side23453_sound⟩
def t23454 : Card gx false := ⟨Group299.side23454,Group299.side23454_sound⟩
def t23455 : Card gx false := ⟨Group299.side23455,Group299.side23455_sound⟩
def t23456 : Card gx false := ⟨Group299.side23456,Group299.side23456_sound⟩
def t23457 : Card gx false := ⟨Group299.side23457,Group299.side23457_sound⟩
def t23458 : Card gx false := ⟨Group299.side23458,Group299.side23458_sound⟩
def t23459 : Card gx false := ⟨Group299.side23459,Group299.side23459_sound⟩
def t23460 : Card gx false := ⟨Group299.side23460,Group299.side23460_sound⟩
def t23461 : Card gx false := ⟨Group299.side23461,Group299.side23461_sound⟩
def t23462 : Card gx false := ⟨Group299.side23462,Group299.side23462_sound⟩
def t23463 : Card gx false := ⟨Group299.side23463,Group299.side23463_sound⟩
def t23464 : Card gx false := ⟨Group299.side23464,Group299.side23464_sound⟩
def t23465 : Card gx false := ⟨Group299.side23465,Group299.side23465_sound⟩
def t23466 : Card gx false := ⟨Group299.side23466,Group299.side23466_sound⟩
def t23467 : Card gx false := ⟨Group299.side23467,Group299.side23467_sound⟩
def t23468 : Card gx false := ⟨Group299.side23468,Group299.side23468_sound⟩
def t23469 : Card gx false := ⟨Group299.side23469,Group299.side23469_sound⟩
def t23470 : Card gx false := ⟨Group299.side23470,Group299.side23470_sound⟩
def t23471 : Card gx false := ⟨Group299.side23471,Group299.side23471_sound⟩
def t23472 : Card gx false := ⟨Group299.side23472,Group299.side23472_sound⟩
def t23473 : Card gx false := ⟨Group299.side23473,Group299.side23473_sound⟩
def t23474 : Card gx false := ⟨Group299.side23474,Group299.side23474_sound⟩
def t23475 : Card gx false := ⟨Group299.side23475,Group299.side23475_sound⟩
def t23476 : Card gx false := ⟨Group299.side23476,Group299.side23476_sound⟩
def t23477 : Card gx false := ⟨Group299.side23477,Group299.side23477_sound⟩
def t23478 : Card gx false := ⟨Group299.side23478,Group299.side23478_sound⟩
def t23479 : Card gx false := ⟨Group299.side23479,Group299.side23479_sound⟩
def t23480 : Card gx false := ⟨Group299.side23480,Group299.side23480_sound⟩
def t23481 : Card gx false := ⟨Group299.side23481,Group299.side23481_sound⟩
def t23482 : Card gx false := ⟨Group299.side23482,Group299.side23482_sound⟩
def t23483 : Card gx false := ⟨Group299.side23483,Group299.side23483_sound⟩
def t23484 : Card gx false := ⟨Group299.side23484,Group299.side23484_sound⟩
def t23485 : Card gx false := ⟨Group299.side23485,Group299.side23485_sound⟩
def t23486 : Card gx false := ⟨Group299.side23486,Group299.side23486_sound⟩
def t23487 : Card gx false := ⟨Group299.side23487,Group299.side23487_sound⟩
def t23488 : Card gx false := ⟨Group299.side23488,Group299.side23488_sound⟩
def t23489 : Card gx false := ⟨Group299.side23489,Group299.side23489_sound⟩
def t23490 : Card gx false := ⟨Group299.side23490,Group299.side23490_sound⟩
def t23491 : Card gx false := ⟨Group299.side23491,Group299.side23491_sound⟩
def t23492 : Card gx false := ⟨Group299.side23492,Group299.side23492_sound⟩
def t23493 : Card gx false := ⟨Group299.side23493,Group299.side23493_sound⟩
def t23494 : Card gx false := ⟨Group299.side23494,Group299.side23494_sound⟩
def t23495 : Card gx false := ⟨Group299.side23495,Group299.side23495_sound⟩
def t22006 : Card gy true := ⟨Group285.side22006,Group285.side22006_sound⟩
def t22149 : Card gy true := ⟨Group286.side22149,Group286.side22149_sound⟩
def t22005 : Card gy true := ⟨Group285.side22005,Group285.side22005_sound⟩
def t22148 : Card gy true := ⟨Group286.side22148,Group286.side22148_sound⟩
def t23496 : Card gx false := ⟨Group299.side23496,Group299.side23496_sound⟩
def t23497 : Card gx false := ⟨Group299.side23497,Group299.side23497_sound⟩
def t23498 : Card gx false := ⟨Group299.side23498,Group299.side23498_sound⟩
def t23499 : Card gx false := ⟨Group299.side23499,Group299.side23499_sound⟩
def t23500 : Card gx false := ⟨Group299.side23500,Group299.side23500_sound⟩
def t23501 : Card gx false := ⟨Group299.side23501,Group299.side23501_sound⟩
def t23502 : Card gx false := ⟨Group299.side23502,Group299.side23502_sound⟩
def t23503 : Card gx false := ⟨Group299.side23503,Group299.side23503_sound⟩
def t23504 : Card gx false := ⟨Group299.side23504,Group299.side23504_sound⟩
def t23505 : Card gx false := ⟨Group299.side23505,Group299.side23505_sound⟩
def t23506 : Card gx false := ⟨Group299.side23506,Group299.side23506_sound⟩
def t23507 : Card gx false := ⟨Group299.side23507,Group299.side23507_sound⟩
def t23508 : Card gx false := ⟨Group299.side23508,Group299.side23508_sound⟩
def t23509 : Card gx false := ⟨Group299.side23509,Group299.side23509_sound⟩
def t23510 : Card gx false := ⟨Group299.side23510,Group299.side23510_sound⟩
def t23511 : Card gx false := ⟨Group299.side23511,Group299.side23511_sound⟩
def t23512 : Card gx false := ⟨Group299.side23512,Group299.side23512_sound⟩
def t23513 : Card gx false := ⟨Group299.side23513,Group299.side23513_sound⟩
def t23514 : Card gx false := ⟨Group299.side23514,Group299.side23514_sound⟩
def t23515 : Card gx false := ⟨Group300.side23515,Group300.side23515_sound⟩
def t23516 : Card gx false := ⟨Group300.side23516,Group300.side23516_sound⟩
def t23517 : Card gx false := ⟨Group300.side23517,Group300.side23517_sound⟩
def t23518 : Card gx false := ⟨Group300.side23518,Group300.side23518_sound⟩
def t22004 : Card gy true := ⟨Group285.side22004,Group285.side22004_sound⟩
def t22003 : Card gy true := ⟨Group285.side22003,Group285.side22003_sound⟩
def t23519 : Card gx false := ⟨Group300.side23519,Group300.side23519_sound⟩
def t23520 : Card gx false := ⟨Group300.side23520,Group300.side23520_sound⟩
def t23521 : Card gx false := ⟨Group300.side23521,Group300.side23521_sound⟩
def t23522 : Card gx false := ⟨Group300.side23522,Group300.side23522_sound⟩
def t22014 : Card gy true := ⟨Group285.side22014,Group285.side22014_sound⟩
def t22065 : Card gy true := ⟨Group285.side22065,Group285.side22065_sound⟩
def t23523 : Card gx false := ⟨Group300.side23523,Group300.side23523_sound⟩
def t23524 : Card gx false := ⟨Group300.side23524,Group300.side23524_sound⟩
def t23525 : Card gx false := ⟨Group300.side23525,Group300.side23525_sound⟩
def t23526 : Card gx false := ⟨Group300.side23526,Group300.side23526_sound⟩
def t23527 : Card gx false := ⟨Group300.side23527,Group300.side23527_sound⟩
def t23528 : Card gx false := ⟨Group300.side23528,Group300.side23528_sound⟩
def t23529 : Card gx false := ⟨Group300.side23529,Group300.side23529_sound⟩
def t23530 : Card gx false := ⟨Group300.side23530,Group300.side23530_sound⟩
def t23531 : Card gx false := ⟨Group300.side23531,Group300.side23531_sound⟩
def t23532 : Card gx false := ⟨Group300.side23532,Group300.side23532_sound⟩
def t23533 : Card gx false := ⟨Group300.side23533,Group300.side23533_sound⟩
def t23534 : Card gx false := ⟨Group300.side23534,Group300.side23534_sound⟩
def t23535 : Card gx false := ⟨Group300.side23535,Group300.side23535_sound⟩
def t23536 : Card gx false := ⟨Group300.side23536,Group300.side23536_sound⟩
def t23537 : Card gx false := ⟨Group300.side23537,Group300.side23537_sound⟩
def t23538 : Card gx false := ⟨Group300.side23538,Group300.side23538_sound⟩
def t23539 : Card gx false := ⟨Group300.side23539,Group300.side23539_sound⟩
def t23540 : Card gx false := ⟨Group300.side23540,Group300.side23540_sound⟩
def t23541 : Card gx false := ⟨Group300.side23541,Group300.side23541_sound⟩
def t23542 : Card gx false := ⟨Group300.side23542,Group300.side23542_sound⟩
def t23543 : Card gx false := ⟨Group300.side23543,Group300.side23543_sound⟩
def t23544 : Card gx false := ⟨Group300.side23544,Group300.side23544_sound⟩
def t23545 : Card gx false := ⟨Group300.side23545,Group300.side23545_sound⟩
def t23546 : Card gx false := ⟨Group300.side23546,Group300.side23546_sound⟩
def t23547 : Card gx false := ⟨Group300.side23547,Group300.side23547_sound⟩
def t23548 : Card gx false := ⟨Group300.side23548,Group300.side23548_sound⟩
def t23549 : Card gx false := ⟨Group300.side23549,Group300.side23549_sound⟩
def t23550 : Card gx false := ⟨Group300.side23550,Group300.side23550_sound⟩
def t23551 : Card gx false := ⟨Group300.side23551,Group300.side23551_sound⟩
def t23552 : Card gx false := ⟨Group300.side23552,Group300.side23552_sound⟩
def t23553 : Card gx false := ⟨Group300.side23553,Group300.side23553_sound⟩
def t23554 : Card gx false := ⟨Group300.side23554,Group300.side23554_sound⟩
def t23555 : Card gx false := ⟨Group300.side23555,Group300.side23555_sound⟩
def t23556 : Card gx false := ⟨Group300.side23556,Group300.side23556_sound⟩
def t23557 : Card gx false := ⟨Group300.side23557,Group300.side23557_sound⟩
def t23558 : Card gx false := ⟨Group300.side23558,Group300.side23558_sound⟩
def t23559 : Card gx false := ⟨Group300.side23559,Group300.side23559_sound⟩
def t23560 : Card gx false := ⟨Group300.side23560,Group300.side23560_sound⟩
def t23561 : Card gx false := ⟨Group300.side23561,Group300.side23561_sound⟩
def t23562 : Card gx false := ⟨Group300.side23562,Group300.side23562_sound⟩
def t23563 : Card gx false := ⟨Group300.side23563,Group300.side23563_sound⟩
def t23564 : Card gx false := ⟨Group300.side23564,Group300.side23564_sound⟩
def t23565 : Card gx false := ⟨Group300.side23565,Group300.side23565_sound⟩
def t23566 : Card gx false := ⟨Group300.side23566,Group300.side23566_sound⟩
def t23567 : Card gx false := ⟨Group300.side23567,Group300.side23567_sound⟩
def t23568 : Card gx false := ⟨Group300.side23568,Group300.side23568_sound⟩
def t23569 : Card gx false := ⟨Group300.side23569,Group300.side23569_sound⟩
def t23570 : Card gx false := ⟨Group300.side23570,Group300.side23570_sound⟩
def t23571 : Card gx false := ⟨Group300.side23571,Group300.side23571_sound⟩
def t23572 : Card gx false := ⟨Group300.side23572,Group300.side23572_sound⟩
def t23573 : Card gx false := ⟨Group300.side23573,Group300.side23573_sound⟩
def t23574 : Card gx false := ⟨Group300.side23574,Group300.side23574_sound⟩
def t23575 : Card gx false := ⟨Group300.side23575,Group300.side23575_sound⟩
def t23576 : Card gx false := ⟨Group300.side23576,Group300.side23576_sound⟩
def t23577 : Card gx false := ⟨Group300.side23577,Group300.side23577_sound⟩
def t23578 : Card gx false := ⟨Group300.side23578,Group300.side23578_sound⟩
def t23579 : Card gx false := ⟨Group300.side23579,Group300.side23579_sound⟩
def t23580 : Card gx false := ⟨Group300.side23580,Group300.side23580_sound⟩
def t23581 : Card gx false := ⟨Group300.side23581,Group300.side23581_sound⟩
def t23582 : Card gx false := ⟨Group300.side23582,Group300.side23582_sound⟩
def t23583 : Card gx false := ⟨Group300.side23583,Group300.side23583_sound⟩
def t23584 : Card gx false := ⟨Group300.side23584,Group300.side23584_sound⟩
def t23585 : Card gx false := ⟨Group300.side23585,Group300.side23585_sound⟩
def t23586 : Card gx false := ⟨Group300.side23586,Group300.side23586_sound⟩
def t23587 : Card gx false := ⟨Group300.side23587,Group300.side23587_sound⟩
def t23588 : Card gx false := ⟨Group300.side23588,Group300.side23588_sound⟩
def t23589 : Card gx false := ⟨Group300.side23589,Group300.side23589_sound⟩
def t23590 : Card gx false := ⟨Group300.side23590,Group300.side23590_sound⟩
def t23591 : Card gx false := ⟨Group300.side23591,Group300.side23591_sound⟩
def t23592 : Card gx false := ⟨Group300.side23592,Group300.side23592_sound⟩
def t23593 : Card gx false := ⟨Group300.side23593,Group300.side23593_sound⟩
def t23594 : Card gx false := ⟨Group300.side23594,Group300.side23594_sound⟩
def t23595 : Card gx false := ⟨Group300.side23595,Group300.side23595_sound⟩
def t23596 : Card gx false := ⟨Group300.side23596,Group300.side23596_sound⟩
def t23597 : Card gx false := ⟨Group300.side23597,Group300.side23597_sound⟩
def t23598 : Card gx false := ⟨Group300.side23598,Group300.side23598_sound⟩
def t23599 : Card gx false := ⟨Group300.side23599,Group300.side23599_sound⟩
def t23600 : Card gx false := ⟨Group300.side23600,Group300.side23600_sound⟩
def t23601 : Card gx false := ⟨Group300.side23601,Group300.side23601_sound⟩
def t23602 : Card gx false := ⟨Group300.side23602,Group300.side23602_sound⟩
def t23603 : Card gx false := ⟨Group300.side23603,Group300.side23603_sound⟩
def t23604 : Card gx false := ⟨Group300.side23604,Group300.side23604_sound⟩
def t23605 : Card gx false := ⟨Group300.side23605,Group300.side23605_sound⟩
def t23606 : Card gx false := ⟨Group300.side23606,Group300.side23606_sound⟩
def t23607 : Card gx false := ⟨Group300.side23607,Group300.side23607_sound⟩
def t23608 : Card gx false := ⟨Group300.side23608,Group300.side23608_sound⟩
def t23609 : Card gx false := ⟨Group300.side23609,Group300.side23609_sound⟩
def t23610 : Card gx false := ⟨Group300.side23610,Group300.side23610_sound⟩
def t23611 : Card gx false := ⟨Group300.side23611,Group300.side23611_sound⟩
def t23612 : Card gx false := ⟨Group300.side23612,Group300.side23612_sound⟩
def t23613 : Card gx false := ⟨Group300.side23613,Group300.side23613_sound⟩
def t23614 : Card gx false := ⟨Group300.side23614,Group300.side23614_sound⟩
def t23615 : Card gx false := ⟨Group300.side23615,Group300.side23615_sound⟩
def t23616 : Card gx false := ⟨Group300.side23616,Group300.side23616_sound⟩
def t23617 : Card gx false := ⟨Group300.side23617,Group300.side23617_sound⟩
def t23618 : Card gx false := ⟨Group300.side23618,Group300.side23618_sound⟩
def t23619 : Card gx false := ⟨Group300.side23619,Group300.side23619_sound⟩
def t23620 : Card gx false := ⟨Group300.side23620,Group300.side23620_sound⟩
def t23621 : Card gx false := ⟨Group300.side23621,Group300.side23621_sound⟩
def t23622 : Card gx false := ⟨Group300.side23622,Group300.side23622_sound⟩
def t23623 : Card gx false := ⟨Group300.side23623,Group300.side23623_sound⟩
def t23624 : Card gx false := ⟨Group300.side23624,Group300.side23624_sound⟩
def t23625 : Card gx false := ⟨Group300.side23625,Group300.side23625_sound⟩
def t23626 : Card gx false := ⟨Group300.side23626,Group300.side23626_sound⟩
def t23627 : Card gx false := ⟨Group300.side23627,Group300.side23627_sound⟩
def t23628 : Card gx false := ⟨Group300.side23628,Group300.side23628_sound⟩
def t23629 : Card gx false := ⟨Group300.side23629,Group300.side23629_sound⟩
def t22176 : Card gy true := ⟨Group286.side22176,Group286.side22176_sound⟩
def t23630 : Card gx false := ⟨Group300.side23630,Group300.side23630_sound⟩
def t23631 : Card gx false := ⟨Group300.side23631,Group300.side23631_sound⟩
def t23632 : Card gx false := ⟨Group300.side23632,Group300.side23632_sound⟩
def t23633 : Card gx false := ⟨Group300.side23633,Group300.side23633_sound⟩
def t23634 : Card gx false := ⟨Group300.side23634,Group300.side23634_sound⟩
def t23635 : Card gx false := ⟨Group300.side23635,Group300.side23635_sound⟩
def t23636 : Card gx false := ⟨Group300.side23636,Group300.side23636_sound⟩
def t23637 : Card gx false := ⟨Group300.side23637,Group300.side23637_sound⟩
def t23638 : Card gx false := ⟨Group300.side23638,Group300.side23638_sound⟩
def t23639 : Card gx false := ⟨Group300.side23639,Group300.side23639_sound⟩
def t23640 : Card gx false := ⟨Group300.side23640,Group300.side23640_sound⟩
def t23641 : Card gx false := ⟨Group300.side23641,Group300.side23641_sound⟩
def t21802 : Card gy true := ⟨Group283.side21802,Group283.side21802_sound⟩
def t21803 : Card gy true := ⟨Group283.side21803,Group283.side21803_sound⟩
def t23642 : Card gx false := ⟨Group300.side23642,Group300.side23642_sound⟩
def t23643 : Card gx false := ⟨Group300.side23643,Group300.side23643_sound⟩
def t23644 : Card gx false := ⟨Group300.side23644,Group300.side23644_sound⟩
def t23645 : Card gx false := ⟨Group300.side23645,Group300.side23645_sound⟩
def t23646 : Card gx false := ⟨Group300.side23646,Group300.side23646_sound⟩
def t23647 : Card gx false := ⟨Group300.side23647,Group300.side23647_sound⟩
def t23648 : Card gx false := ⟨Group300.side23648,Group300.side23648_sound⟩
def t23649 : Card gx false := ⟨Group300.side23649,Group300.side23649_sound⟩
def t23650 : Card gx false := ⟨Group300.side23650,Group300.side23650_sound⟩
def t23651 : Card gx false := ⟨Group300.side23651,Group300.side23651_sound⟩
def t23652 : Card gx false := ⟨Group300.side23652,Group300.side23652_sound⟩
def t23653 : Card gx false := ⟨Group300.side23653,Group300.side23653_sound⟩
def t23654 : Card gx false := ⟨Group300.side23654,Group300.side23654_sound⟩
def t23655 : Card gx false := ⟨Group300.side23655,Group300.side23655_sound⟩
def t23656 : Card gx false := ⟨Group300.side23656,Group300.side23656_sound⟩
def t23657 : Card gx false := ⟨Group300.side23657,Group300.side23657_sound⟩
def t23658 : Card gx false := ⟨Group300.side23658,Group300.side23658_sound⟩
def t23659 : Card gx false := ⟨Group300.side23659,Group300.side23659_sound⟩
def t23660 : Card gx false := ⟨Group300.side23660,Group300.side23660_sound⟩
def t23661 : Card gx false := ⟨Group300.side23661,Group300.side23661_sound⟩
def t23662 : Card gx false := ⟨Group300.side23662,Group300.side23662_sound⟩
def t23663 : Card gx false := ⟨Group300.side23663,Group300.side23663_sound⟩
def t23664 : Card gx false := ⟨Group300.side23664,Group300.side23664_sound⟩
def t23665 : Card gx false := ⟨Group300.side23665,Group300.side23665_sound⟩
def t23666 : Card gx false := ⟨Group300.side23666,Group300.side23666_sound⟩
def t23667 : Card gx false := ⟨Group300.side23667,Group300.side23667_sound⟩
def t23668 : Card gx false := ⟨Group300.side23668,Group300.side23668_sound⟩
def t23669 : Card gx false := ⟨Group300.side23669,Group300.side23669_sound⟩
def t23670 : Card gx false := ⟨Group300.side23670,Group300.side23670_sound⟩
def t23671 : Card gx false := ⟨Group300.side23671,Group300.side23671_sound⟩
def t23672 : Card gx false := ⟨Group300.side23672,Group300.side23672_sound⟩
def t23673 : Card gx false := ⟨Group300.side23673,Group300.side23673_sound⟩
def t23674 : Card gx false := ⟨Group300.side23674,Group300.side23674_sound⟩
def t23675 : Card gx false := ⟨Group300.side23675,Group300.side23675_sound⟩
def t23676 : Card gx false := ⟨Group300.side23676,Group300.side23676_sound⟩
def t23677 : Card gx false := ⟨Group300.side23677,Group300.side23677_sound⟩
def t23678 : Card gx false := ⟨Group300.side23678,Group300.side23678_sound⟩
def t23679 : Card gx false := ⟨Group300.side23679,Group300.side23679_sound⟩
def t23680 : Card gx false := ⟨Group300.side23680,Group300.side23680_sound⟩
def t23681 : Card gx false := ⟨Group300.side23681,Group300.side23681_sound⟩
def t23682 : Card gx false := ⟨Group300.side23682,Group300.side23682_sound⟩
def t22178 : Card gy true := ⟨Group286.side22178,Group286.side22178_sound⟩
def t22179 : Card gy true := ⟨Group286.side22179,Group286.side22179_sound⟩
def t23683 : Card gx false := ⟨Group300.side23683,Group300.side23683_sound⟩
def t23684 : Card gx false := ⟨Group300.side23684,Group300.side23684_sound⟩
def t23685 : Card gx false := ⟨Group300.side23685,Group300.side23685_sound⟩
def t23686 : Card gx false := ⟨Group300.side23686,Group300.side23686_sound⟩
def t23687 : Card gx false := ⟨Group300.side23687,Group300.side23687_sound⟩
def t23688 : Card gx false := ⟨Group300.side23688,Group300.side23688_sound⟩
def t23689 : Card gx false := ⟨Group300.side23689,Group300.side23689_sound⟩
def t23690 : Card gx false := ⟨Group300.side23690,Group300.side23690_sound⟩
def t23691 : Card gx false := ⟨Group300.side23691,Group300.side23691_sound⟩
def t23692 : Card gx false := ⟨Group300.side23692,Group300.side23692_sound⟩
def t23693 : Card gx false := ⟨Group300.side23693,Group300.side23693_sound⟩
def t23694 : Card gx false := ⟨Group300.side23694,Group300.side23694_sound⟩
def t23695 : Card gx false := ⟨Group300.side23695,Group300.side23695_sound⟩
def t23696 : Card gx false := ⟨Group300.side23696,Group300.side23696_sound⟩
def t23697 : Card gx false := ⟨Group300.side23697,Group300.side23697_sound⟩
def t23698 : Card gx false := ⟨Group300.side23698,Group300.side23698_sound⟩
def t23699 : Card gx false := ⟨Group300.side23699,Group300.side23699_sound⟩
def t23700 : Card gx false := ⟨Group300.side23700,Group300.side23700_sound⟩
def t23701 : Card gx false := ⟨Group300.side23701,Group300.side23701_sound⟩
def t23702 : Card gx false := ⟨Group300.side23702,Group300.side23702_sound⟩
def t23703 : Card gx false := ⟨Group300.side23703,Group300.side23703_sound⟩
def t23704 : Card gx false := ⟨Group300.side23704,Group300.side23704_sound⟩
def t23705 : Card gx false := ⟨Group300.side23705,Group300.side23705_sound⟩
def t23706 : Card gx false := ⟨Group300.side23706,Group300.side23706_sound⟩
def t23707 : Card gx false := ⟨Group300.side23707,Group300.side23707_sound⟩
def t23708 : Card gx false := ⟨Group300.side23708,Group300.side23708_sound⟩
def t23709 : Card gx false := ⟨Group300.side23709,Group300.side23709_sound⟩
def t23710 : Card gx false := ⟨Group300.side23710,Group300.side23710_sound⟩
def t23711 : Card gx false := ⟨Group300.side23711,Group300.side23711_sound⟩
def t23712 : Card gx false := ⟨Group300.side23712,Group300.side23712_sound⟩
def t23713 : Card gx false := ⟨Group300.side23713,Group300.side23713_sound⟩
def t23714 : Card gx false := ⟨Group300.side23714,Group300.side23714_sound⟩
def t23715 : Card gx false := ⟨Group300.side23715,Group300.side23715_sound⟩
def t23716 : Card gx false := ⟨Group300.side23716,Group300.side23716_sound⟩
def t23717 : Card gx false := ⟨Group300.side23717,Group300.side23717_sound⟩
def t23718 : Card gx false := ⟨Group300.side23718,Group300.side23718_sound⟩
def t23719 : Card gx false := ⟨Group300.side23719,Group300.side23719_sound⟩
def t23720 : Card gx false := ⟨Group300.side23720,Group300.side23720_sound⟩
def t23721 : Card gx false := ⟨Group300.side23721,Group300.side23721_sound⟩
def t23722 : Card gx false := ⟨Group300.side23722,Group300.side23722_sound⟩
def t23723 : Card gx false := ⟨Group300.side23723,Group300.side23723_sound⟩
def t23724 : Card gx false := ⟨Group300.side23724,Group300.side23724_sound⟩
def t23725 : Card gx false := ⟨Group300.side23725,Group300.side23725_sound⟩
def t23726 : Card gx false := ⟨Group300.side23726,Group300.side23726_sound⟩
def t23727 : Card gx false := ⟨Group300.side23727,Group300.side23727_sound⟩
def t23728 : Card gx false := ⟨Group300.side23728,Group300.side23728_sound⟩
def t23729 : Card gx false := ⟨Group300.side23729,Group300.side23729_sound⟩
def t23730 : Card gx false := ⟨Group300.side23730,Group300.side23730_sound⟩
def t23731 : Card gx false := ⟨Group300.side23731,Group300.side23731_sound⟩
def t23732 : Card gx false := ⟨Group300.side23732,Group300.side23732_sound⟩
def t23733 : Card gx false := ⟨Group300.side23733,Group300.side23733_sound⟩
def t23734 : Card gx false := ⟨Group300.side23734,Group300.side23734_sound⟩
def t23735 : Card gx false := ⟨Group300.side23735,Group300.side23735_sound⟩
def t23736 : Card gx false := ⟨Group300.side23736,Group300.side23736_sound⟩
def t23737 : Card gx false := ⟨Group300.side23737,Group300.side23737_sound⟩
def t23738 : Card gx false := ⟨Group300.side23738,Group300.side23738_sound⟩
def t23739 : Card gx false := ⟨Group300.side23739,Group300.side23739_sound⟩
def t23740 : Card gx false := ⟨Group300.side23740,Group300.side23740_sound⟩
def t23741 : Card gx false := ⟨Group300.side23741,Group300.side23741_sound⟩
def t23742 : Card gx false := ⟨Group300.side23742,Group300.side23742_sound⟩
def t23743 : Card gx false := ⟨Group300.side23743,Group300.side23743_sound⟩
def t23744 : Card gx false := ⟨Group300.side23744,Group300.side23744_sound⟩
def t23745 : Card gx false := ⟨Group300.side23745,Group300.side23745_sound⟩
def t23746 : Card gx false := ⟨Group300.side23746,Group300.side23746_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 377500000000000000000000000
(.left false 250000000000000000000000000
(.stop 47 t23060 t21779)
(.right false 188750000000000000000000000
(.stop 31 t23061 t21781)
(.stop 47 t23061 t21782)))
(.left false 250000000000000000000000000
(.right false 566250000000000000000000000
(.stop 47 t23060 t21783)
(.left false 125000000000000000000000000
(.stop 63 t23062 t21784)
(.stop 95 t23063 t21784)))
(.right false 566250000000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t23064 t21783)
(.right true 176250000000000000000000000
(.stop 47 t23065 t21792)
(.stop 47 t23065 t21790)))
(.left false 375000000000000000000000000
(.right true 176250000000000000000000000
(.stop 47 t23064 t21794)
(.stop 95 t23064 t21793))
(.right true 176250000000000000000000000
(.stop 47 t23065 t21794)
(.left true 176250000000000000000000000
(.stop 63 t23067 t21793)
(.stop 63 t23066 t21793)))))))
(.right false 377500000000000000000000000
(.left false 750000000000000000000000000
(.right false 188750000000000000000000000
(.stop 31 t23068 t21781)
(.stop 47 t23068 t21782))
(.right false 188750000000000000000000000
(.stop 47 t23069 t21781)
(.stop 47 t23069 t21782)))
(.left false 750000000000000000000000000
(.right false 566250000000000000000000000
(.right true 176250000000000000000000000
(.stop 47 t23068 t21792)
(.left true 176250000000000000000000000
(.stop 63 t23071 t21790)
(.stop 63 t23070 t21790)))
(.right true 176250000000000000000000000
(.stop 95 t23068 t21794)
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 63 t23075 t21793)
(.stop 95 t23074 t21793))
(.left false 625000000000000000000000000
(.stop 95 t23072 t21793)
(.right true 220312500000000000000000000
(.stop 63 t23073 t21988)
(.stop 95 t23073 t21987))))))
(.right false 566250000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t23069 t21792)
(.left true 176250000000000000000000000
(.stop 63 t23077 t21790)
(.stop 95 t23076 t21790)))
(.right true 176250000000000000000000000
(.stop 127 t23069 t21794)
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 63 t23082 t21793)
(.stop 95 t23081 t21793))
(.right true 220312500000000000000000000
(.stop 95 t23076 t21988)
(.left true 220312500000000000000000000
(.stop 95 t23080 t21987)
(.left false 875000000000000000000000000
(.stop 95 t23078 t21987)
(.stop 95 t23079 t21987))))))))))

theorem tree11_ok : Route.test 92 359 51410042138886 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 377500000000000000000000000
(.left false 250000000000000000000000000
(.stop 47 t23060 t21797)
(.right false 188750000000000000000000000
(.stop 31 t23061 t21798)
(.stop 47 t23061 t21799)))
(.right false 566250000000000000000000000
(.left false 250000000000000000000000000
(.stop 47 t23060 t21800)
(.left false 375000000000000000000000000
(.stop 47 t23064 t21800)
(.stop 47 t23065 t21800)))
(.left false 250000000000000000000000000
(.stop 95 t23060 t21801)
(.left false 375000000000000000000000000
(.stop 95 t23064 t21801)
(.left true 176250000000000000000000000
(.stop 63 t23067 t21801)
(.stop 63 t23066 t21801))))))
(.right false 377500000000000000000000000
(.left false 750000000000000000000000000
(.right false 188750000000000000000000000
(.stop 31 t23068 t21798)
(.stop 47 t23068 t21799))
(.right false 188750000000000000000000000
(.stop 47 t23069 t21798)
(.stop 47 t23069 t21799)))
(.right false 566250000000000000000000000
(.left false 750000000000000000000000000
(.left true 176250000000000000000000000
(.stop 63 t23071 t21800)
(.stop 63 t23070 t21800))
(.left true 176250000000000000000000000
(.stop 63 t23077 t21800)
(.right false 471875000000000000000000000
(.stop 47 t23076 t22170)
(.stop 63 t23076 t22171))))
(.left false 750000000000000000000000000
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 63 t23075 t21801)
(.stop 95 t23074 t21801))
(.left false 625000000000000000000000000
(.stop 95 t23072 t21801)
(.stop 95 t23073 t21801)))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 63 t23082 t21801)
(.stop 95 t23081 t21801))
(.right false 660625000000000000000000000
(.stop 95 t23076 t22198)
(.left true 220312500000000000000000000
(.stop 95 t23080 t22199)
(.stop 95 t23083 t22199))))))))

theorem tree10_ok : Route.test 92 359 51410042138886 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1426250000000000000000000000
(.left false 250000000000000000000000000
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t23084 t21781)
(.stop 95 t23084 t21782))
(.left true 905078125000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t23085 t21779)
(.stop 47 t23086 t21779))
(.left false 125000000000000000000000000
(.left true 1147050781250000000000000000
(.stop 31 t23087 t21779)
(.stop 31 t23088 t21779))
(.left true 1147050781250000000000000000
(.stop 31 t23089 t21779)
(.stop 31 t23090 t21779)))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.stop 47 t23091 t21783)
(.stop 47 t23092 t21783))
(.left true 309453125000000000000000000
(.stop 47 t23093 t21783)
(.stop 47 t23094 t21783)))
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t23091 t21784)
(.right true 176250000000000000000000000
(.stop 47 t23092 t21794)
(.stop 63 t23092 t21793)))
(.left true 309453125000000000000000000
(.stop 95 t23093 t21784)
(.left true 402519531250000000000000000
(.stop 63 t23095 t21784)
(.stop 63 t23096 t21784)))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t23085 t21783)
(.stop 63 t23086 t21783))
(.left false 125000000000000000000000000
(.left true 700332031250000000000000000
(.stop 63 t23097 t21784)
(.stop 63 t23098 t21784))
(.left true 700332031250000000000000000
(.stop 47 t23099 t21784)
(.stop 63 t23100 t21784))))
(.left false 125000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t23087 t21783)
(.stop 47 t23088 t21783))
(.left true 1147050781250000000000000000
(.left false 62500000000000000000000000
(.stop 47 t23101 t21784)
(.stop 47 t23102 t21784))
(.left false 62500000000000000000000000
(.stop 47 t23103 t21784)
(.stop 47 t23104 t21784))))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t23089 t21783)
(.stop 31 t23090 t21783))
(.left true 1147050781250000000000000000
(.left false 187500000000000000000000000
(.stop 47 t23105 t21784)
(.stop 47 t23106 t21784))
(.left false 187500000000000000000000000
(.stop 47 t23107 t21784)
(.stop 47 t23108 t21784))))))))
(.left true 532812500000000000000000000
(.right false 377500000000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t23109 t21781)
(.stop 47 t23109 t21782))
(.right false 188750000000000000000000000
(.stop 47 t23110 t21781)
(.stop 47 t23110 t21782)))
(.right false 566250000000000000000000000
(.left false 375000000000000000000000000
(.left true 309453125000000000000000000
(.stop 47 t23111 t21783)
(.stop 63 t23112 t21783))
(.left true 309453125000000000000000000
(.stop 47 t23113 t21783)
(.stop 63 t23114 t21783)))
(.left false 375000000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 47 t23111 t21794)
(.stop 63 t23111 t21793))
(.right true 176250000000000000000000000
(.stop 47 t23112 t21794)
(.left false 312500000000000000000000000
(.stop 63 t23115 t21793)
(.stop 63 t23116 t21793))))
(.right true 176250000000000000000000000
(.stop 63 t23110 t21794)
(.left true 309453125000000000000000000
(.stop 63 t23113 t21793)
(.left true 402519531250000000000000000
(.stop 63 t23117 t21793)
(.stop 63 t23118 t21793)))))))
(.right false 377500000000000000000000000
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.stop 63 t23119 t21779)
(.right false 188750000000000000000000000
(.stop 47 t23120 t21781)
(.stop 47 t23120 t21782)))
(.left false 375000000000000000000000000
(.left true 1147050781250000000000000000
(.stop 31 t23121 t21779)
(.stop 31 t23122 t21779))
(.left true 1147050781250000000000000000
(.stop 47 t23123 t21779)
(.stop 47 t23124 t21779))))
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t23125 t21783)
(.stop 47 t23126 t21783))
(.left true 700332031250000000000000000
(.stop 63 t23125 t21784)
(.stop 63 t23126 t21784)))
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t23127 t21783)
(.stop 47 t23128 t21783))
(.left true 700332031250000000000000000
(.stop 63 t23127 t21784)
(.stop 63 t23128 t21784))))
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t23121 t21783)
(.stop 47 t23122 t21783))
(.left true 1147050781250000000000000000
(.left false 312500000000000000000000000
(.stop 47 t23129 t21784)
(.stop 47 t23130 t21784))
(.left false 312500000000000000000000000
(.stop 47 t23131 t21784)
(.stop 47 t23132 t21784))))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t23123 t21783)
(.stop 47 t23124 t21783))
(.left true 1147050781250000000000000000
(.left false 437500000000000000000000000
(.stop 47 t23133 t21784)
(.stop 47 t23134 t21784))
(.left false 437500000000000000000000000
(.stop 47 t23135 t21784)
(.stop 47 t23136 t21784)))))))))
(.left true 2915312500000000000000000000
(.left false 250000000000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left false 125000000000000000000000000
(.left true 1742675781250000000000000000
(.stop 31 t23137 t21779)
(.stop 31 t23138 t21779))
(.left true 1742675781250000000000000000
(.stop 31 t23139 t21779)
(.stop 31 t23140 t21779)))
(.left false 125000000000000000000000000
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.stop 31 t23137 t21783)
(.left true 1579809570312500000000000000
(.stop 47 t23141 t21784)
(.stop 31 t23142 t21784)))
(.right false 566250000000000000000000000
(.stop 31 t23138 t21783)
(.stop 47 t23138 t21784)))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.stop 31 t23139 t21783)
(.left false 187500000000000000000000000
(.stop 47 t23143 t21784)
(.stop 31 t23144 t21784)))
(.right false 566250000000000000000000000
(.stop 31 t23140 t21783)
(.stop 47 t23140 t21784)))))
(.right false 377500000000000000000000000
(.left false 125000000000000000000000000
(.left true 2487207031250000000000000000
(.stop 31 t23145 t21779)
(.stop 31 t23146 t21779))
(.left true 2487207031250000000000000000
(.left true 2287114257812500000000000000
(.stop 31 t23147 t21779)
(.stop 31 t23148 t21779))
(.left true 2696606445312500000000000000
(.stop 31 t23149 t21779)
(.stop 23 t23150 t21779))))
(.left false 125000000000000000000000000
(.left true 2487207031250000000000000000
(.right false 566250000000000000000000000
(.stop 31 t23145 t21783)
(.stop 31 t23145 t21784))
(.right false 566250000000000000000000000
(.stop 31 t23146 t21783)
(.stop 31 t23146 t21784)))
(.left true 2487207031250000000000000000
(.right false 566250000000000000000000000
(.stop 31 t23151 t21783)
(.stop 31 t23151 t21784))
(.right false 566250000000000000000000000
(.stop 31 t23152 t21783)
(.stop 31 t23152 t21784))))))
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left false 375000000000000000000000000
(.left true 1742675781250000000000000000
(.stop 31 t23153 t21779)
(.left false 312500000000000000000000000
(.stop 31 t23154 t21779)
(.stop 31 t23155 t21779)))
(.left true 1742675781250000000000000000
(.stop 63 t23156 t21779)
(.left false 437500000000000000000000000
(.stop 47 t23157 t21779)
(.left true 1914848632812500000000000000
(.stop 31 t23158 t21779)
(.stop 31 t23159 t21779)))))
(.left false 375000000000000000000000000
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.stop 31 t23153 t21783)
(.left false 312500000000000000000000000
(.stop 47 t23160 t21784)
(.stop 47 t23161 t21784)))
(.right false 566250000000000000000000000
(.stop 47 t23162 t21783)
(.left false 312500000000000000000000000
(.stop 31 t23154 t21784)
(.stop 31 t23155 t21784))))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.stop 47 t23156 t21783)
(.left false 437500000000000000000000000
(.stop 47 t23163 t21784)
(.stop 47 t23164 t21784)))
(.right false 566250000000000000000000000
(.left false 437500000000000000000000000
(.stop 31 t23157 t21783)
(.stop 47 t23165 t21783))
(.left false 437500000000000000000000000
(.stop 31 t23157 t21784)
(.stop 47 t23165 t21784))))))
(.left false 375000000000000000000000000
(.right false 377500000000000000000000000
(.left true 2487207031250000000000000000
(.left false 312500000000000000000000000
(.stop 31 t23166 t21779)
(.stop 31 t23167 t21779))
(.left false 312500000000000000000000000
(.stop 31 t23168 t21779)
(.left true 2696606445312500000000000000
(.stop 23 t23169 t21779)
(.stop 23 t23170 t21779))))
(.left true 2487207031250000000000000000
(.right false 566250000000000000000000000
(.left false 312500000000000000000000000
(.stop 31 t23166 t21783)
(.stop 31 t23167 t21783))
(.left false 312500000000000000000000000
(.stop 31 t23166 t21784)
(.stop 31 t23167 t21784)))
(.right false 566250000000000000000000000
(.left false 312500000000000000000000000
(.stop 31 t23168 t21783)
(.stop 31 t23171 t21783))
(.left false 312500000000000000000000000
(.stop 31 t23168 t21784)
(.stop 31 t23171 t21784)))))
(.right false 377500000000000000000000000
(.left true 2487207031250000000000000000
(.left false 437500000000000000000000000
(.left true 2287114257812500000000000000
(.stop 31 t23172 t21779)
(.stop 31 t23173 t21779))
(.left true 2287114257812500000000000000
(.stop 31 t23174 t21779)
(.stop 31 t23175 t21779)))
(.left false 437500000000000000000000000
(.left true 2696606445312500000000000000
(.stop 31 t23176 t21779)
(.stop 23 t23177 t21779))
(.left true 2696606445312500000000000000
(.stop 31 t23178 t21779)
(.stop 31 t23179 t21779))))
(.left true 2487207031250000000000000000
(.right false 566250000000000000000000000
(.left false 437500000000000000000000000
(.stop 31 t23180 t21783)
(.left true 2287114257812500000000000000
(.stop 31 t23174 t21783)
(.stop 31 t23175 t21783)))
(.left false 437500000000000000000000000
(.stop 47 t23180 t21784)
(.left true 2287114257812500000000000000
(.stop 31 t23174 t21784)
(.stop 31 t23175 t21784))))
(.right false 566250000000000000000000000
(.left false 437500000000000000000000000
(.stop 47 t23181 t21783)
(.left true 2696606445312500000000000000
(.stop 31 t23178 t21783)
(.stop 23 t23179 t21783)))
(.left false 437500000000000000000000000
(.left true 2696606445312500000000000000
(.stop 31 t23176 t21784)
(.stop 23 t23177 t21784))
(.left true 2696606445312500000000000000
(.stop 31 t23178 t21784)
(.stop 31 t23179 t21784)))))))))
(.left false 250000000000000000000000000
(.left true 3883203125000000000000000000
(.right false 377500000000000000000000000
(.left false 125000000000000000000000000
(.left true 3380644531250000000000000000
(.stop 31 t23182 t21779)
(.stop 23 t23183 t21779))
(.left true 3380644531250000000000000000
(.left true 3143325195312500000000000000
(.stop 23 t23184 t21779)
(.stop 23 t23185 t21779))
(.stop 23 t23186 t21779)))
(.left false 125000000000000000000000000
(.left true 3380644531250000000000000000
(.right false 566250000000000000000000000
(.stop 23 t23182 t21783)
(.stop 23 t23182 t21784))
(.stop 23 t23183 t21844))
(.left true 3380644531250000000000000000
(.right false 566250000000000000000000000
(.stop 31 t23187 t21783)
(.stop 31 t23187 t21784))
(.right false 566250000000000000000000000
(.stop 23 t23186 t21783)
(.stop 23 t23186 t21784)))))
(.left false 125000000000000000000000000
(.left true 4422988281250000000000000000
(.right false 377500000000000000000000000
(.stop 23 t23188 t21779)
(.stop 23 t23188 t21844))
(.right false 377500000000000000000000000
(.stop 23 t23189 t21779)
(.stop 23 t23189 t21844)))
(.left true 4422988281250000000000000000
(.right false 377500000000000000000000000
(.stop 23 t23190 t21779)
(.stop 23 t23190 t21844))
(.right false 377500000000000000000000000
(.stop 23 t23191 t21779)
(.stop 23 t23191 t21844)))))
(.left true 3883203125000000000000000000
(.left false 375000000000000000000000000
(.right false 377500000000000000000000000
(.left true 3380644531250000000000000000
(.left false 312500000000000000000000000
(.stop 23 t23192 t21779)
(.stop 31 t23193 t21779))
(.left false 312500000000000000000000000
(.stop 23 t23194 t21779)
(.stop 23 t23195 t21779)))
(.left true 3380644531250000000000000000
(.right false 566250000000000000000000000
(.left false 312500000000000000000000000
(.stop 23 t23192 t21783)
(.stop 23 t23193 t21783))
(.left false 312500000000000000000000000
(.stop 23 t23192 t21784)
(.stop 23 t23193 t21784)))
(.left false 312500000000000000000000000
(.stop 23 t23194 t21844)
(.stop 23 t23195 t21844))))
(.left true 3380644531250000000000000000
(.right false 377500000000000000000000000
(.left false 437500000000000000000000000
(.left true 3143325195312500000000000000
(.stop 23 t23196 t21779)
(.stop 23 t23197 t21779))
(.left true 3143325195312500000000000000
(.stop 23 t23198 t21779)
(.stop 23 t23199 t21779)))
(.left false 437500000000000000000000000
(.right false 566250000000000000000000000
(.stop 31 t23200 t21783)
(.stop 31 t23200 t21784))
(.left true 3143325195312500000000000000
(.right false 566250000000000000000000000
(.stop 23 t23198 t21783)
(.stop 23 t23198 t21784))
(.stop 31 t23199 t21844))))
(.right false 377500000000000000000000000
(.left false 437500000000000000000000000
(.stop 23 t23201 t21779)
(.stop 23 t23202 t21779))
(.left false 437500000000000000000000000
(.left true 3627270507812500000000000000
(.stop 23 t23203 t21844)
(.stop 23 t23204 t21844))
(.left true 3627270507812500000000000000
(.stop 23 t23205 t21844)
(.stop 23 t23206 t21844))))))
(.left false 375000000000000000000000000
(.left true 4422988281250000000000000000
(.right false 377500000000000000000000000
(.stop 23 t23207 t21779)
(.stop 31 t23207 t21844))
(.right false 377500000000000000000000000
(.stop 23 t23208 t21779)
(.stop 23 t23208 t21844)))
(.left true 4422988281250000000000000000
(.right false 377500000000000000000000000
(.left false 437500000000000000000000000
(.stop 23 t23209 t21779)
(.stop 23 t23210 t21779))
(.left false 437500000000000000000000000
(.stop 23 t23209 t21844)
(.stop 23 t23210 t21844)))
(.right false 377500000000000000000000000
(.stop 23 t23211 t21779)
(.stop 23 t23211 t21844))))))))
(.left true 1426250000000000000000000000
(.left false 750000000000000000000000000
(.left true 532812500000000000000000000
(.right false 377500000000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t23212 t21781)
(.left false 625000000000000000000000000
(.stop 47 t23213 t21782)
(.stop 47 t23214 t21782)))
(.right false 566250000000000000000000000
(.left false 625000000000000000000000000
(.right true 176250000000000000000000000
(.stop 47 t23213 t21792)
(.left true 309453125000000000000000000
(.stop 47 t23215 t21790)
(.stop 47 t23216 t21790)))
(.right true 176250000000000000000000000
(.stop 47 t23214 t21792)
(.left true 309453125000000000000000000
(.stop 47 t23217 t21790)
(.stop 63 t23218 t21790))))
(.left false 625000000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t23213 t21794)
(.left true 309453125000000000000000000
(.stop 95 t23215 t21793)
(.left true 402519531250000000000000000
(.stop 63 t23219 t21793)
(.stop 63 t23220 t21793))))
(.right true 176250000000000000000000000
(.stop 63 t23214 t21794)
(.left true 309453125000000000000000000
(.stop 95 t23217 t21793)
(.left true 402519531250000000000000000
(.stop 63 t23221 t21793)
(.stop 63 t23222 t21793)))))))
(.right false 377500000000000000000000000
(.left true 905078125000000000000000000
(.left false 625000000000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t23223 t21781)
(.stop 47 t23223 t21782))
(.right false 188750000000000000000000000
(.stop 47 t23224 t21781)
(.stop 47 t23224 t21782)))
(.left false 625000000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t23225 t21779)
(.stop 47 t23226 t21779))
(.left true 1147050781250000000000000000
(.stop 47 t23227 t21779)
(.stop 63 t23228 t21779))))
(.left true 905078125000000000000000000
(.left false 625000000000000000000000000
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t23229 t21783)
(.stop 47 t23230 t21783))
(.left true 700332031250000000000000000
(.stop 63 t23229 t21784)
(.stop 63 t23230 t21784)))
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t23231 t21783)
(.stop 47 t23232 t21783))
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.stop 47 t23231 t21794)
(.stop 63 t23231 t21793))
(.stop 63 t23232 t21784))))
(.left false 625000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t23225 t21783)
(.stop 47 t23226 t21783))
(.left true 1147050781250000000000000000
(.left false 562500000000000000000000000
(.stop 47 t23233 t21784)
(.stop 47 t23234 t21784))
(.left false 562500000000000000000000000
(.stop 47 t23235 t21784)
(.stop 47 t23236 t21784))))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t23227 t21783)
(.stop 47 t23228 t21783))
(.left true 1147050781250000000000000000
(.stop 63 t23227 t21784)
(.left false 687500000000000000000000000
(.stop 47 t23237 t21784)
(.stop 47 t23238 t21784))))))))
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t23239 t21781)
(.right false 283125000000000000000000000
(.stop 47 t23239 t21823)
(.stop 63 t23239 t21824)))
(.left true 905078125000000000000000000
(.left false 875000000000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t23240 t21781)
(.stop 47 t23240 t21782))
(.right false 188750000000000000000000000
(.stop 47 t23241 t21781)
(.stop 47 t23241 t21782)))
(.left false 875000000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t23242 t21779)
(.right false 188750000000000000000000000
(.stop 47 t23243 t21781)
(.stop 47 t23243 t21782)))
(.right false 188750000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t23244 t21781)
(.stop 47 t23245 t21781))
(.left true 1147050781250000000000000000
(.stop 47 t23244 t21782)
(.stop 47 t23245 t21782))))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t23239 t21792)
(.left false 875000000000000000000000000
(.right false 471875000000000000000000000
(.stop 47 t23246 t21889)
(.stop 63 t23246 t21890))
(.right false 471875000000000000000000000
(.stop 47 t23247 t21889)
(.stop 63 t23247 t21890))))
(.right true 176250000000000000000000000
(.left false 875000000000000000000000000
(.stop 63 t23246 t21794)
(.stop 63 t23247 t21794))
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t23248 t21793)
(.left true 402519531250000000000000000
(.stop 95 t23249 t21793)
(.stop 63 t23250 t21793)))
(.left true 309453125000000000000000000
(.right true 220312500000000000000000000
(.stop 95 t23251 t21988)
(.stop 95 t23251 t21987))
(.right true 220312500000000000000000000
(.stop 63 t23252 t21988)
(.stop 127 t23252 t21987))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 875000000000000000000000000
(.right true 176250000000000000000000000
(.stop 47 t23240 t21792)
(.stop 63 t23240 t21790))
(.right true 176250000000000000000000000
(.stop 47 t23241 t21792)
(.stop 63 t23241 t21790)))
(.left false 875000000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t23240 t21794)
(.left true 700332031250000000000000000
(.stop 63 t23253 t21793)
(.stop 63 t23254 t21793)))
(.right true 176250000000000000000000000
(.stop 63 t23241 t21794)
(.left true 700332031250000000000000000
(.stop 63 t23255 t21793)
(.stop 63 t23256 t21793)))))
(.left false 875000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t23242 t21783)
(.stop 63 t23243 t21783))
(.left true 1147050781250000000000000000
(.stop 63 t23242 t21784)
(.left false 812500000000000000000000000
(.stop 47 t23257 t21784)
(.stop 47 t23258 t21784))))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t23244 t21783)
(.stop 63 t23245 t21783))
(.left true 1147050781250000000000000000
(.stop 63 t23244 t21784)
(.right true 176250000000000000000000000
(.stop 47 t23245 t21794)
(.stop 63 t23245 t21793)))))))))
(.left false 750000000000000000000000000
(.left true 2915312500000000000000000000
(.left true 2096328125000000000000000000
(.left false 625000000000000000000000000
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.left false 562500000000000000000000000
(.stop 47 t23259 t21779)
(.stop 47 t23260 t21779))
(.left false 562500000000000000000000000
(.left true 1914848632812500000000000000
(.stop 31 t23261 t21779)
(.stop 31 t23262 t21779))
(.left true 1914848632812500000000000000
(.stop 31 t23263 t21779)
(.stop 47 t23264 t21779))))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.stop 47 t23265 t21783)
(.left false 562500000000000000000000000
(.stop 47 t23259 t21784)
(.stop 47 t23260 t21784)))
(.right false 566250000000000000000000000
(.left false 562500000000000000000000000
(.stop 47 t23266 t21783)
(.left true 1914848632812500000000000000
(.stop 31 t23263 t21783)
(.stop 31 t23264 t21783)))
(.left false 562500000000000000000000000
(.left true 1914848632812500000000000000
(.stop 31 t23261 t21784)
(.stop 31 t23262 t21784))
(.left true 1914848632812500000000000000
(.stop 31 t23263 t21784)
(.stop 47 t23264 t21784))))))
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.right false 188750000000000000000000000
(.stop 47 t23267 t21781)
(.stop 63 t23267 t21782))
(.left false 687500000000000000000000000
(.left true 1914848632812500000000000000
(.stop 47 t23268 t21779)
(.right false 188750000000000000000000000
(.stop 31 t23269 t21781)
(.stop 47 t23269 t21782)))
(.left true 1914848632812500000000000000
(.stop 47 t23270 t21779)
(.right false 188750000000000000000000000
(.stop 47 t23271 t21781)
(.stop 47 t23271 t21782)))))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.left false 687500000000000000000000000
(.stop 47 t23272 t21783)
(.stop 47 t23273 t21783))
(.left false 687500000000000000000000000
(.stop 47 t23272 t21784)
(.stop 47 t23273 t21784)))
(.right false 566250000000000000000000000
(.left false 687500000000000000000000000
(.left true 1914848632812500000000000000
(.stop 31 t23268 t21783)
(.stop 47 t23269 t21783))
(.left true 1914848632812500000000000000
(.stop 47 t23270 t21783)
(.stop 47 t23271 t21783)))
(.left false 687500000000000000000000000
(.left true 1914848632812500000000000000
(.stop 47 t23268 t21784)
(.stop 47 t23269 t21784))
(.left true 1914848632812500000000000000
(.stop 47 t23270 t21784)
(.stop 47 t23271 t21784)))))))
(.left false 625000000000000000000000000
(.right false 377500000000000000000000000
(.left true 2487207031250000000000000000
(.left false 562500000000000000000000000
(.left true 2287114257812500000000000000
(.stop 47 t23274 t21779)
(.right false 188750000000000000000000000
(.stop 31 t23275 t21781)
(.stop 31 t23275 t21782)))
(.left true 2287114257812500000000000000
(.right false 188750000000000000000000000
(.stop 31 t23276 t21781)
(.stop 31 t23276 t21782))
(.right false 188750000000000000000000000
(.stop 31 t23277 t21781)
(.stop 47 t23277 t21782))))
(.left false 562500000000000000000000000
(.left true 2696606445312500000000000000
(.right false 188750000000000000000000000
(.stop 31 t23278 t21781)
(.stop 31 t23278 t21782))
(.stop 47 t23279 t21779))
(.left true 2696606445312500000000000000
(.right false 188750000000000000000000000
(.stop 31 t23280 t21781)
(.stop 47 t23280 t21782))
(.right false 188750000000000000000000000
(.stop 31 t23281 t21781)
(.stop 31 t23281 t21782)))))
(.left true 2487207031250000000000000000
(.right false 566250000000000000000000000
(.left false 562500000000000000000000000
(.left true 2287114257812500000000000000
(.stop 31 t23274 t21783)
(.stop 31 t23275 t21783))
(.left true 2287114257812500000000000000
(.stop 47 t23276 t21783)
(.stop 47 t23277 t21783)))
(.left false 562500000000000000000000000
(.left true 2287114257812500000000000000
(.stop 31 t23274 t21784)
(.stop 31 t23275 t21784))
(.left true 2287114257812500000000000000
(.stop 47 t23276 t21784)
(.stop 95 t23277 t21784))))
(.left false 562500000000000000000000000
(.right false 566250000000000000000000000
(.left true 2696606445312500000000000000
(.stop 31 t23278 t21783)
(.stop 31 t23279 t21783))
(.left true 2696606445312500000000000000
(.stop 31 t23278 t21784)
(.stop 31 t23279 t21784)))
(.right false 566250000000000000000000000
(.left true 2696606445312500000000000000
(.stop 47 t23280 t21783)
(.stop 47 t23281 t21783))
(.left true 2696606445312500000000000000
(.left false 593750000000000000000000000
(.stop 31 t23282 t21784)
(.stop 31 t23283 t21784))
(.left false 593750000000000000000000000
(.stop 31 t23284 t21784)
(.stop 31 t23285 t21784)))))))
(.right false 377500000000000000000000000
(.left true 2487207031250000000000000000
(.left false 687500000000000000000000000
(.left true 2287114257812500000000000000
(.right false 188750000000000000000000000
(.stop 47 t23286 t21781)
(.stop 47 t23286 t21782))
(.right false 188750000000000000000000000
(.stop 95 t23287 t21781)
(.left false 656250000000000000000000000
(.stop 31 t23288 t21782)
(.stop 47 t23289 t21782))))
(.left true 2287114257812500000000000000
(.right false 188750000000000000000000000
(.stop 47 t23290 t21781)
(.left false 718750000000000000000000000
(.stop 47 t23291 t21782)
(.stop 47 t23292 t21782)))
(.right false 188750000000000000000000000
(.left false 718750000000000000000000000
(.stop 47 t23293 t21781)
(.stop 47 t23294 t21781))
(.left false 718750000000000000000000000
(.stop 47 t23293 t21782)
(.left true 2385997314453125000000000000
(.stop 47 t23295 t21782)
(.stop 47 t23296 t21782))))))
(.left false 687500000000000000000000000
(.left true 2696606445312500000000000000
(.right false 188750000000000000000000000
(.left false 656250000000000000000000000
(.stop 31 t23297 t21781)
(.stop 31 t23298 t21781))
(.left false 656250000000000000000000000
(.stop 31 t23297 t21782)
(.stop 47 t23298 t21782)))
(.right false 188750000000000000000000000
(.left false 656250000000000000000000000
(.stop 31 t23299 t21781)
(.stop 31 t23300 t21781))
(.left false 656250000000000000000000000
(.stop 31 t23299 t21782)
(.stop 31 t23300 t21782))))
(.left true 2696606445312500000000000000
(.right false 188750000000000000000000000
(.left false 718750000000000000000000000
(.stop 47 t23301 t21781)
(.stop 47 t23302 t21781))
(.left false 718750000000000000000000000
(.stop 47 t23301 t21782)
(.left true 2590743408203125000000000000
(.stop 47 t23303 t21782)
(.stop 47 t23304 t21782))))
(.right false 188750000000000000000000000
(.left false 718750000000000000000000000
(.stop 47 t23305 t21781)
(.left true 2804796142578125000000000000
(.stop 31 t23306 t21781)
(.stop 31 t23307 t21781)))
(.left false 718750000000000000000000000
(.stop 47 t23305 t21782)
(.left true 2804796142578125000000000000
(.stop 31 t23306 t21782)
(.stop 31 t23307 t21782)))))))
(.left true 2487207031250000000000000000
(.left false 687500000000000000000000000
(.right false 566250000000000000000000000
(.left true 2287114257812500000000000000
(.stop 47 t23286 t21783)
(.left false 656250000000000000000000000
(.stop 47 t23288 t21783)
(.stop 47 t23289 t21783)))
(.left true 2287114257812500000000000000
(.left false 656250000000000000000000000
(.stop 47 t23308 t21784)
(.stop 47 t23309 t21784))
(.left false 656250000000000000000000000
(.stop 47 t23288 t21784)
(.stop 63 t23289 t21784))))
(.right false 566250000000000000000000000
(.left true 2287114257812500000000000000
(.left false 718750000000000000000000000
(.stop 47 t23291 t21783)
(.stop 47 t23292 t21783))
(.left false 718750000000000000000000000
(.stop 63 t23293 t21783)
(.left true 2385997314453125000000000000
(.stop 47 t23295 t21783)
(.stop 47 t23296 t21783))))
(.left true 2287114257812500000000000000
(.left false 718750000000000000000000000
(.stop 47 t23291 t21784)
(.stop 63 t23292 t21784))
(.left false 718750000000000000000000000
(.left true 2385997314453125000000000000
(.stop 47 t23310 t21784)
(.stop 47 t23311 t21784))
(.left true 2385997314453125000000000000
(.stop 47 t23295 t21784)
(.stop 47 t23296 t21784))))))
(.left false 687500000000000000000000000
(.right false 566250000000000000000000000
(.left true 2696606445312500000000000000
(.left false 656250000000000000000000000
(.stop 31 t23297 t21783)
(.stop 47 t23298 t21783))
(.left false 656250000000000000000000000
(.stop 31 t23299 t21783)
(.stop 47 t23300 t21783)))
(.left true 2696606445312500000000000000
(.left false 656250000000000000000000000
(.stop 47 t23297 t21784)
(.stop 63 t23298 t21784))
(.left false 656250000000000000000000000
(.stop 47 t23299 t21784)
(.stop 63 t23300 t21784))))
(.right false 566250000000000000000000000
(.left true 2696606445312500000000000000
(.left false 718750000000000000000000000
(.stop 95 t23301 t21783)
(.left true 2590743408203125000000000000
(.stop 47 t23303 t21783)
(.stop 47 t23304 t21783)))
(.left false 718750000000000000000000000
(.left true 2804796142578125000000000000
(.stop 31 t23312 t21783)
(.stop 31 t23313 t21783))
(.left true 2804796142578125000000000000
(.stop 47 t23306 t21783)
(.stop 31 t23307 t21783))))
(.left true 2696606445312500000000000000
(.left false 718750000000000000000000000
(.left true 2590743408203125000000000000
(.stop 47 t23314 t21784)
(.stop 47 t23315 t21784))
(.left true 2590743408203125000000000000
(.stop 47 t23303 t21784)
(.stop 47 t23304 t21784)))
(.left false 718750000000000000000000000
(.left true 2804796142578125000000000000
(.stop 47 t23312 t21784)
(.stop 31 t23313 t21784))
(.left true 2804796142578125000000000000
(.stop 47 t23306 t21784)
(.stop 47 t23307 t21784))))))))))
(.left true 3883203125000000000000000000
(.left false 625000000000000000000000000
(.left true 3380644531250000000000000000
(.right false 377500000000000000000000000
(.left false 562500000000000000000000000
(.left true 3143325195312500000000000000
(.stop 31 t23316 t21779)
(.stop 23 t23317 t21779))
(.left true 3143325195312500000000000000
(.right false 188750000000000000000000000
(.stop 31 t23318 t21781)
(.stop 31 t23318 t21782))
(.stop 31 t23319 t21779)))
(.left false 562500000000000000000000000
(.left true 3143325195312500000000000000
(.right false 566250000000000000000000000
(.stop 23 t23316 t21783)
(.stop 31 t23316 t21784))
(.right false 566250000000000000000000000
(.stop 23 t23317 t21783)
(.stop 23 t23317 t21784)))
(.left true 3143325195312500000000000000
(.right false 566250000000000000000000000
(.stop 31 t23318 t21783)
(.stop 31 t23318 t21784))
(.right false 566250000000000000000000000
(.stop 23 t23319 t21783)
(.stop 23 t23319 t21784)))))
(.right false 377500000000000000000000000
(.left false 562500000000000000000000000
(.left true 3627270507812500000000000000
(.stop 23 t23320 t21779)
(.stop 23 t23321 t21779))
(.left true 3627270507812500000000000000
(.stop 23 t23322 t21779)
(.stop 23 t23323 t21779)))
(.left false 562500000000000000000000000
(.left true 3627270507812500000000000000
(.stop 23 t23320 t21844)
(.stop 23 t23321 t21844))
(.left true 3627270507812500000000000000
(.stop 31 t23322 t21844)
(.stop 23 t23323 t21844)))))
(.left true 3380644531250000000000000000
(.right false 377500000000000000000000000
(.left false 687500000000000000000000000
(.left true 3143325195312500000000000000
(.right false 188750000000000000000000000
(.stop 47 t23324 t21781)
(.stop 47 t23324 t21782))
(.right false 188750000000000000000000000
(.stop 31 t23325 t21781)
(.stop 31 t23325 t21782)))
(.left true 3143325195312500000000000000
(.right false 188750000000000000000000000
(.left false 718750000000000000000000000
(.stop 31 t23326 t21781)
(.stop 31 t23327 t21781))
(.left false 718750000000000000000000000
(.stop 31 t23326 t21782)
(.stop 47 t23327 t21782)))
(.left false 718750000000000000000000000
(.stop 31 t23328 t21779)
(.stop 47 t23329 t21779))))
(.left false 687500000000000000000000000
(.left true 3143325195312500000000000000
(.right false 566250000000000000000000000
(.left false 656250000000000000000000000
(.stop 31 t23330 t21783)
(.stop 31 t23331 t21783))
(.left false 656250000000000000000000000
(.stop 31 t23330 t21784)
(.stop 31 t23331 t21784)))
(.right false 566250000000000000000000000
(.stop 31 t23325 t21783)
(.stop 31 t23325 t21784)))
(.left true 3143325195312500000000000000
(.right false 566250000000000000000000000
(.left false 718750000000000000000000000
(.stop 31 t23326 t21783)
(.stop 47 t23327 t21783))
(.left false 718750000000000000000000000
(.stop 47 t23326 t21784)
(.left true 3028155517578125000000000000
(.stop 31 t23332 t21784)
(.stop 31 t23333 t21784))))
(.right false 566250000000000000000000000
(.left false 718750000000000000000000000
(.stop 31 t23328 t21783)
(.stop 31 t23329 t21783))
(.left false 718750000000000000000000000
(.stop 31 t23328 t21784)
(.stop 31 t23329 t21784))))))
(.right false 377500000000000000000000000
(.left false 687500000000000000000000000
(.left true 3627270507812500000000000000
(.stop 23 t23334 t21779)
(.stop 23 t23335 t21779))
(.left true 3627270507812500000000000000
(.stop 31 t23336 t21779)
(.stop 23 t23337 t21779)))
(.left false 687500000000000000000000000
(.left true 3627270507812500000000000000
(.right false 566250000000000000000000000
(.stop 23 t23334 t21783)
(.stop 23 t23334 t21784))
(.stop 23 t23335 t21844))
(.left true 3627270507812500000000000000
(.right false 566250000000000000000000000
(.stop 31 t23336 t21783)
(.stop 31 t23336 t21784))
(.stop 47 t23337 t21844))))))
(.left false 625000000000000000000000000
(.left true 4422988281250000000000000000
(.right false 377500000000000000000000000
(.left false 562500000000000000000000000
(.stop 23 t23338 t21779)
(.stop 23 t23339 t21779))
(.left false 562500000000000000000000000
(.stop 23 t23338 t21844)
(.left true 4148442382812500000000000000
(.stop 23 t23340 t21844)
(.stop 23 t23341 t21844))))
(.right false 377500000000000000000000000
(.left false 562500000000000000000000000
(.stop 23 t23342 t21779)
(.stop 23 t23343 t21779))
(.left false 562500000000000000000000000
(.stop 23 t23342 t21844)
(.stop 23 t23343 t21844))))
(.left true 4422988281250000000000000000
(.right false 377500000000000000000000000
(.left false 687500000000000000000000000
(.stop 31 t23344 t21779)
(.left true 4148442382812500000000000000
(.stop 23 t23345 t21779)
(.stop 23 t23346 t21779)))
(.left false 687500000000000000000000000
(.left true 4148442382812500000000000000
(.stop 23 t23347 t21844)
(.stop 23 t23348 t21844))
(.left true 4148442382812500000000000000
(.stop 23 t23345 t21844)
(.stop 23 t23346 t21844))))
(.right false 377500000000000000000000000
(.left false 687500000000000000000000000
(.stop 23 t23349 t21779)
(.stop 23 t23350 t21779))
(.left false 687500000000000000000000000
(.stop 23 t23349 t21844)
(.stop 23 t23350 t21844)))))))
(.left true 2915312500000000000000000000
(.left true 2096328125000000000000000000
(.left false 875000000000000000000000000
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.right false 188750000000000000000000000
(.stop 63 t23351 t21781)
(.left false 812500000000000000000000000
(.stop 47 t23352 t21782)
(.stop 47 t23353 t21782)))
(.left false 812500000000000000000000000
(.left true 1914848632812500000000000000
(.stop 47 t23354 t21779)
(.right false 188750000000000000000000000
(.stop 47 t23355 t21781)
(.stop 47 t23355 t21782)))
(.right false 188750000000000000000000000
(.left true 1914848632812500000000000000
(.stop 47 t23356 t21781)
(.stop 47 t23357 t21781))
(.left true 1914848632812500000000000000
(.stop 47 t23356 t21782)
(.stop 47 t23357 t21782)))))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t23352 t21783)
(.stop 47 t23353 t21783))
(.left false 812500000000000000000000000
(.stop 47 t23352 t21784)
(.stop 47 t23353 t21784)))
(.right false 566250000000000000000000000
(.left false 812500000000000000000000000
(.left true 1914848632812500000000000000
(.stop 47 t23354 t21783)
(.stop 47 t23355 t21783))
(.left true 1914848632812500000000000000
(.stop 47 t23356 t21783)
(.stop 63 t23357 t21783)))
(.left false 812500000000000000000000000
(.left true 1914848632812500000000000000
(.stop 47 t23354 t21784)
(.stop 47 t23355 t21784))
(.left true 1914848632812500000000000000
(.stop 47 t23356 t21784)
(.stop 63 t23357 t21784))))))
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.right false 188750000000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t23358 t21781)
(.stop 47 t23359 t21781))
(.left false 937500000000000000000000000
(.stop 47 t23358 t21782)
(.stop 47 t23359 t21782)))
(.left false 937500000000000000000000000
(.right false 188750000000000000000000000
(.left true 1914848632812500000000000000
(.stop 47 t23360 t21781)
(.stop 47 t23361 t21781))
(.left true 1914848632812500000000000000
(.stop 47 t23360 t21782)
(.stop 47 t23361 t21782)))
(.right false 188750000000000000000000000
(.left true 1914848632812500000000000000
(.stop 47 t23362 t21781)
(.stop 47 t23363 t21781))
(.left true 1914848632812500000000000000
(.stop 47 t23362 t21782)
(.stop 63 t23363 t21782)))))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t23358 t21783)
(.stop 47 t23359 t21783))
(.left false 937500000000000000000000000
(.stop 63 t23358 t21784)
(.stop 63 t23359 t21784)))
(.right false 566250000000000000000000000
(.left false 937500000000000000000000000
(.left true 1914848632812500000000000000
(.stop 47 t23360 t21783)
(.stop 95 t23361 t21783))
(.left true 1914848632812500000000000000
(.stop 47 t23362 t21783)
(.left false 968750000000000000000000000
(.stop 47 t23364 t21783)
(.stop 47 t23365 t21783))))
(.left false 937500000000000000000000000
(.left true 1914848632812500000000000000
(.stop 47 t23360 t21784)
(.left false 906250000000000000000000000
(.stop 47 t23366 t21784)
(.stop 47 t23367 t21784)))
(.left true 1914848632812500000000000000
(.stop 47 t23362 t21784)
(.left false 968750000000000000000000000
(.stop 47 t23364 t21784)
(.stop 63 t23365 t21784))))))))
(.left false 875000000000000000000000000
(.right false 377500000000000000000000000
(.left true 2487207031250000000000000000
(.left false 812500000000000000000000000
(.left true 2287114257812500000000000000
(.right false 188750000000000000000000000
(.left false 781250000000000000000000000
(.stop 47 t23368 t21781)
(.stop 47 t23369 t21781))
(.left false 781250000000000000000000000
(.stop 47 t23368 t21782)
(.stop 47 t23369 t21782)))
(.right false 188750000000000000000000000
(.left false 781250000000000000000000000
(.left true 2385997314453125000000000000
(.stop 47 t23370 t21781)
(.stop 47 t23371 t21781))
(.left true 2385997314453125000000000000
(.stop 47 t23372 t21781)
(.stop 47 t23373 t21781)))
(.left false 781250000000000000000000000
(.left true 2385997314453125000000000000
(.stop 47 t23370 t21782)
(.stop 47 t23371 t21782))
(.left true 2385997314453125000000000000
(.stop 47 t23372 t21782)
(.stop 47 t23373 t21782)))))
(.left true 2287114257812500000000000000
(.right false 188750000000000000000000000
(.left false 843750000000000000000000000
(.stop 47 t23374 t21781)
(.stop 47 t23375 t21781))
(.left false 843750000000000000000000000
(.stop 47 t23374 t21782)
(.stop 63 t23375 t21782)))
(.right false 188750000000000000000000000
(.left false 843750000000000000000000000
(.left true 2385997314453125000000000000
(.stop 47 t23376 t21781)
(.stop 47 t23377 t21781))
(.left true 2385997314453125000000000000
(.stop 47 t23378 t21781)
(.stop 47 t23379 t21781)))
(.left false 843750000000000000000000000
(.left true 2385997314453125000000000000
(.stop 47 t23376 t21782)
(.stop 63 t23377 t21782))
(.left true 2385997314453125000000000000
(.stop 47 t23378 t21782)
(.right false 283125000000000000000000000
(.stop 47 t23379 t21823)
(.stop 47 t23379 t21824)))))))
(.left false 812500000000000000000000000
(.left true 2696606445312500000000000000
(.right false 188750000000000000000000000
(.left false 781250000000000000000000000
(.left true 2590743408203125000000000000
(.stop 47 t23380 t21781)
(.stop 47 t23381 t21781))
(.left true 2590743408203125000000000000
(.stop 47 t23382 t21781)
(.stop 47 t23383 t21781)))
(.left false 781250000000000000000000000
(.left true 2590743408203125000000000000
(.stop 47 t23380 t21782)
(.stop 47 t23381 t21782))
(.left true 2590743408203125000000000000
(.stop 47 t23382 t21782)
(.stop 47 t23383 t21782))))
(.right false 188750000000000000000000000
(.left false 781250000000000000000000000
(.left true 2804796142578125000000000000
(.stop 47 t23384 t21781)
(.stop 31 t23385 t21781))
(.left true 2804796142578125000000000000
(.stop 47 t23386 t21781)
(.stop 47 t23387 t21781)))
(.left false 781250000000000000000000000
(.left true 2804796142578125000000000000
(.stop 47 t23384 t21782)
(.stop 31 t23385 t21782))
(.left true 2804796142578125000000000000
(.stop 47 t23386 t21782)
(.stop 47 t23387 t21782)))))
(.left true 2696606445312500000000000000
(.right false 188750000000000000000000000
(.left false 843750000000000000000000000
(.left true 2590743408203125000000000000
(.stop 47 t23388 t21781)
(.stop 47 t23389 t21781))
(.left true 2590743408203125000000000000
(.right false 94375000000000000000000000
(.stop 47 t23390 t21933)
(.stop 47 t23390 t21934))
(.left false 859375000000000000000000000
(.stop 47 t23391 t21781)
(.stop 47 t23392 t21781))))
(.left false 843750000000000000000000000
(.left true 2590743408203125000000000000
(.right false 283125000000000000000000000
(.stop 47 t23388 t21823)
(.stop 47 t23388 t21824))
(.right false 283125000000000000000000000
(.stop 47 t23389 t21823)
(.stop 47 t23389 t21824)))
(.left true 2590743408203125000000000000
(.right false 283125000000000000000000000
(.stop 47 t23390 t21823)
(.stop 63 t23390 t21824))
(.right false 283125000000000000000000000
(.stop 63 t23393 t21823)
(.stop 63 t23393 t21824)))))
(.right false 188750000000000000000000000
(.left false 843750000000000000000000000
(.left true 2804796142578125000000000000
(.stop 47 t23394 t21781)
(.stop 47 t23395 t21781))
(.left true 2804796142578125000000000000
(.left false 859375000000000000000000000
(.stop 47 t23396 t21781)
(.stop 47 t23397 t21781))
(.left false 859375000000000000000000000
(.stop 47 t23398 t21781)
(.stop 47 t23399 t21781))))
(.left false 843750000000000000000000000
(.left true 2804796142578125000000000000
(.right false 283125000000000000000000000
(.stop 47 t23394 t21823)
(.stop 47 t23394 t21824))
(.right false 283125000000000000000000000
(.stop 47 t23395 t21823)
(.stop 47 t23395 t21824)))
(.left true 2804796142578125000000000000
(.right false 283125000000000000000000000
(.stop 63 t23400 t21823)
(.stop 95 t23400 t21824))
(.right false 283125000000000000000000000
(.stop 47 t23401 t21823)
(.stop 47 t23401 t21824))))))))
(.left true 2487207031250000000000000000
(.left false 812500000000000000000000000
(.right false 566250000000000000000000000
(.left true 2287114257812500000000000000
(.left false 781250000000000000000000000
(.stop 47 t23368 t21783)
(.stop 63 t23369 t21783))
(.left false 781250000000000000000000000
(.left true 2385997314453125000000000000
(.stop 47 t23370 t21783)
(.stop 47 t23371 t21783))
(.left true 2385997314453125000000000000
(.stop 47 t23372 t21783)
(.stop 63 t23373 t21783))))
(.left true 2287114257812500000000000000
(.left false 781250000000000000000000000
(.stop 95 t23368 t21784)
(.left true 2190557861328125000000000000
(.stop 47 t23402 t21784)
(.stop 47 t23403 t21784)))
(.left false 781250000000000000000000000
(.left true 2385997314453125000000000000
(.stop 47 t23370 t21784)
(.right false 660625000000000000000000000
(.stop 47 t23371 t23404)
(.stop 47 t23371 t23405)))
(.left true 2385997314453125000000000000
(.stop 63 t23372 t21784)
(.right false 660625000000000000000000000
(.stop 47 t23373 t23404)
(.stop 47 t23373 t23405))))))
(.right false 566250000000000000000000000
(.left true 2287114257812500000000000000
(.left false 843750000000000000000000000
(.left true 2190557861328125000000000000
(.stop 47 t23406 t21783)
(.stop 47 t23407 t21783))
(.left true 2190557861328125000000000000
(.stop 47 t23408 t21783)
(.stop 47 t23409 t21783)))
(.left false 843750000000000000000000000
(.left true 2385997314453125000000000000
(.stop 47 t23376 t21783)
(.right false 471875000000000000000000000
(.stop 47 t23377 t22145)
(.stop 47 t23377 t22146)))
(.left true 2385997314453125000000000000
(.stop 63 t23378 t21783)
(.right false 471875000000000000000000000
(.stop 47 t23379 t22145)
(.stop 47 t23379 t22146)))))
(.left true 2287114257812500000000000000
(.left false 843750000000000000000000000
(.left true 2190557861328125000000000000
(.stop 47 t23406 t21784)
(.stop 47 t23407 t21784))
(.left true 2190557861328125000000000000
(.stop 47 t23408 t21784)
(.stop 47 t23409 t21784)))
(.left false 843750000000000000000000000
(.left true 2385997314453125000000000000
(.right false 660625000000000000000000000
(.stop 47 t23376 t23404)
(.stop 47 t23376 t23405))
(.right false 660625000000000000000000000
(.stop 47 t23377 t23404)
(.stop 47 t23377 t23405)))
(.left true 2385997314453125000000000000
(.right false 660625000000000000000000000
(.stop 47 t23378 t23404)
(.stop 47 t23378 t23405))
(.right false 660625000000000000000000000
(.stop 63 t23379 t23404)
(.stop 63 t23379 t23405)))))))
(.left false 812500000000000000000000000
(.left true 2696606445312500000000000000
(.right false 566250000000000000000000000
(.left false 781250000000000000000000000
(.left true 2590743408203125000000000000
(.stop 47 t23380 t21783)
(.stop 47 t23381 t21783))
(.left true 2590743408203125000000000000
(.right false 471875000000000000000000000
(.stop 47 t23382 t22145)
(.stop 47 t23382 t22146))
(.right false 471875000000000000000000000
(.stop 47 t23383 t22145)
(.stop 47 t23383 t22146))))
(.left false 781250000000000000000000000
(.left true 2590743408203125000000000000
(.right false 660625000000000000000000000
(.stop 47 t23380 t23404)
(.stop 47 t23380 t23405))
(.right false 660625000000000000000000000
(.stop 47 t23381 t23404)
(.stop 47 t23381 t23405)))
(.left true 2590743408203125000000000000
(.right false 660625000000000000000000000
(.stop 47 t23382 t23404)
(.stop 47 t23382 t23405))
(.right false 660625000000000000000000000
(.stop 47 t23383 t23404)
(.stop 47 t23383 t23405)))))
(.right false 566250000000000000000000000
(.left false 781250000000000000000000000
(.left true 2804796142578125000000000000
(.stop 47 t23384 t21783)
(.stop 47 t23385 t21783))
(.left true 2804796142578125000000000000
(.right false 471875000000000000000000000
(.stop 47 t23386 t22145)
(.stop 47 t23386 t22146))
(.stop 63 t23387 t21783)))
(.left false 781250000000000000000000000
(.left true 2804796142578125000000000000
(.right false 660625000000000000000000000
(.stop 47 t23384 t23404)
(.stop 47 t23384 t23405))
(.stop 47 t23385 t21784))
(.left true 2804796142578125000000000000
(.right false 660625000000000000000000000
(.stop 47 t23386 t23404)
(.stop 47 t23386 t23405))
(.right false 660625000000000000000000000
(.stop 47 t23387 t23404)
(.stop 47 t23387 t23405))))))
(.left true 2696606445312500000000000000
(.right false 566250000000000000000000000
(.left false 843750000000000000000000000
(.left true 2590743408203125000000000000
(.right false 471875000000000000000000000
(.stop 47 t23388 t22145)
(.stop 47 t23388 t22146))
(.right false 471875000000000000000000000
(.stop 47 t23389 t22145)
(.stop 47 t23389 t22146)))
(.left true 2590743408203125000000000000
(.right false 471875000000000000000000000
(.stop 63 t23390 t22145)
(.left false 859375000000000000000000000
(.stop 47 t23410 t22146)
(.stop 47 t23411 t22146)))
(.right false 471875000000000000000000000
(.left false 859375000000000000000000000
(.stop 47 t23391 t22145)
(.stop 47 t23392 t22145))
(.left false 859375000000000000000000000
(.stop 47 t23391 t22146)
(.stop 47 t23392 t22146)))))
(.left false 843750000000000000000000000
(.left true 2590743408203125000000000000
(.right false 660625000000000000000000000
(.stop 63 t23388 t23404)
(.stop 95 t23388 t23405))
(.right false 660625000000000000000000000
(.stop 63 t23389 t23404)
(.left false 828125000000000000000000000
(.stop 47 t23412 t23405)
(.stop 47 t23413 t23405))))
(.left true 2590743408203125000000000000
(.right false 660625000000000000000000000
(.left false 859375000000000000000000000
(.stop 47 t23410 t23404)
(.stop 63 t23411 t23404))
(.left false 859375000000000000000000000
(.stop 63 t23410 t23405)
(.stop 63 t23411 t23405)))
(.right false 660625000000000000000000000
(.left false 859375000000000000000000000
(.stop 47 t23391 t23404)
(.stop 63 t23392 t23404))
(.left false 859375000000000000000000000
(.stop 63 t23391 t23405)
(.stop 63 t23392 t23405))))))
(.right false 566250000000000000000000000
(.left false 843750000000000000000000000
(.left true 2804796142578125000000000000
(.right false 471875000000000000000000000
(.stop 47 t23394 t22145)
(.stop 47 t23394 t22146))
(.right false 471875000000000000000000000
(.stop 47 t23395 t22145)
(.stop 47 t23395 t22146)))
(.left true 2804796142578125000000000000
(.right false 471875000000000000000000000
(.left false 859375000000000000000000000
(.stop 47 t23396 t22145)
(.stop 47 t23397 t22145))
(.left false 859375000000000000000000000
(.stop 47 t23396 t22146)
(.stop 47 t23397 t22146)))
(.right false 471875000000000000000000000
(.stop 63 t23401 t22145)
(.left false 859375000000000000000000000
(.stop 47 t23398 t22146)
(.stop 47 t23399 t22146)))))
(.left false 843750000000000000000000000
(.left true 2804796142578125000000000000
(.right false 660625000000000000000000000
(.stop 63 t23394 t23404)
(.left false 828125000000000000000000000
(.stop 47 t23414 t23405)
(.stop 47 t23415 t23405)))
(.right false 660625000000000000000000000
(.stop 47 t23395 t23404)
(.stop 47 t23395 t23405)))
(.left true 2804796142578125000000000000
(.right false 660625000000000000000000000
(.left false 859375000000000000000000000
(.stop 47 t23396 t23404)
(.stop 63 t23397 t23404))
(.left false 859375000000000000000000000
(.stop 47 t23396 t23405)
(.stop 63 t23397 t23405)))
(.right false 660625000000000000000000000
(.left false 859375000000000000000000000
(.stop 47 t23398 t23404)
(.stop 47 t23399 t23404))
(.left false 859375000000000000000000000
(.stop 47 t23398 t23405)
(.stop 47 t23399 t23405))))))))))
(.right false 377500000000000000000000000
(.left true 2487207031250000000000000000
(.left false 937500000000000000000000000
(.left true 2287114257812500000000000000
(.right false 188750000000000000000000000
(.left false 906250000000000000000000000
(.stop 47 t23416 t21781)
(.stop 47 t23417 t21781))
(.left false 906250000000000000000000000
(.stop 95 t23416 t21782)
(.left true 2190557861328125000000000000
(.stop 47 t23418 t21782)
(.stop 47 t23419 t21782))))
(.right false 188750000000000000000000000
(.left false 906250000000000000000000000
(.left true 2385997314453125000000000000
(.stop 47 t23420 t21781)
(.stop 63 t23421 t21781))
(.left true 2385997314453125000000000000
(.stop 47 t23422 t21781)
(.stop 63 t23423 t21781)))
(.left false 906250000000000000000000000
(.left true 2385997314453125000000000000
(.stop 47 t23420 t21782)
(.right false 283125000000000000000000000
(.stop 47 t23421 t21823)
(.stop 47 t23421 t21824)))
(.left true 2385997314453125000000000000
(.stop 63 t23422 t21782)
(.right false 283125000000000000000000000
(.stop 47 t23423 t21823)
(.stop 63 t23423 t21824))))))
(.left true 2287114257812500000000000000
(.right false 188750000000000000000000000
(.left false 968750000000000000000000000
(.stop 47 t23424 t21781)
(.stop 47 t23425 t21781))
(.left false 968750000000000000000000000
(.left true 2190557861328125000000000000
(.stop 47 t23426 t21782)
(.stop 47 t23427 t21782))
(.left true 2190557861328125000000000000
(.stop 47 t23428 t21782)
(.stop 47 t23429 t21782))))
(.right false 188750000000000000000000000
(.left false 968750000000000000000000000
(.left true 2385997314453125000000000000
(.stop 47 t23430 t21781)
(.right false 94375000000000000000000000
(.stop 47 t23431 t21933)
(.stop 47 t23431 t21934)))
(.left true 2385997314453125000000000000
(.stop 47 t23432 t21781)
(.left false 984375000000000000000000000
(.stop 47 t23433 t21781)
(.stop 47 t23434 t21781))))
(.left false 968750000000000000000000000
(.left true 2385997314453125000000000000
(.stop 63 t23430 t21782)
(.right false 283125000000000000000000000
(.stop 63 t23431 t21823)
(.stop 63 t23431 t21824)))
(.left true 2385997314453125000000000000
(.stop 95 t23432 t21782)
(.right false 283125000000000000000000000
(.stop 63 t23435 t21823)
(.stop 63 t23435 t21824)))))))
(.left false 937500000000000000000000000
(.left true 2696606445312500000000000000
(.right false 188750000000000000000000000
(.left false 906250000000000000000000000
(.left true 2590743408203125000000000000
(.left false 890625000000000000000000000
(.stop 47 t23436 t21781)
(.stop 63 t23437 t21781))
(.left false 890625000000000000000000000
(.stop 63 t23438 t21781)
(.right false 94375000000000000000000000
(.stop 47 t23439 t21933)
(.stop 47 t23439 t21934))))
(.left true 2590743408203125000000000000
(.left false 921875000000000000000000000
(.stop 63 t23440 t21781)
(.right false 94375000000000000000000000
(.stop 47 t23441 t21933)
(.stop 47 t23441 t21934)))
(.left false 921875000000000000000000000
(.right false 94375000000000000000000000
(.stop 47 t23442 t21933)
(.stop 47 t23442 t21934))
(.right false 94375000000000000000000000
(.stop 47 t23443 t21933)
(.stop 63 t23443 t21934)))))
(.left false 906250000000000000000000000
(.left true 2590743408203125000000000000
(.right false 283125000000000000000000000
(.stop 63 t23444 t21823)
(.left false 890625000000000000000000000
(.stop 47 t23436 t21824)
(.stop 47 t23437 t21824)))
(.right false 283125000000000000000000000
(.left false 890625000000000000000000000
(.stop 47 t23438 t21823)
(.stop 47 t23439 t21823))
(.left false 890625000000000000000000000
(.stop 47 t23438 t21824)
(.stop 47 t23439 t21824))))
(.left true 2590743408203125000000000000
(.right false 283125000000000000000000000
(.left false 921875000000000000000000000
(.stop 47 t23440 t21823)
(.stop 47 t23441 t21823))
(.left false 921875000000000000000000000
(.stop 47 t23440 t21824)
(.stop 63 t23441 t21824)))
(.right false 283125000000000000000000000
(.left false 921875000000000000000000000
(.stop 63 t23442 t21823)
(.stop 63 t23443 t21823))
(.left false 921875000000000000000000000
(.stop 63 t23442 t21824)
(.left true 2643384094238281250000000000
(.stop 47 t23445 t21824)
(.stop 47 t23446 t21824)))))))
(.left false 906250000000000000000000000
(.right false 188750000000000000000000000
(.left true 2804796142578125000000000000
(.left false 890625000000000000000000000
(.stop 63 t23447 t21781)
(.right false 94375000000000000000000000
(.stop 47 t23448 t21933)
(.stop 47 t23448 t21934)))
(.left false 890625000000000000000000000
(.stop 47 t23449 t21781)
(.stop 63 t23450 t21781)))
(.left true 2804796142578125000000000000
(.right false 283125000000000000000000000
(.left false 890625000000000000000000000
(.stop 47 t23447 t21823)
(.stop 47 t23448 t21823))
(.left false 890625000000000000000000000
(.stop 47 t23447 t21824)
(.stop 47 t23448 t21824)))
(.right false 283125000000000000000000000
(.left false 890625000000000000000000000
(.stop 47 t23449 t21823)
(.stop 47 t23450 t21823))
(.left false 890625000000000000000000000
(.stop 47 t23449 t21824)
(.stop 47 t23450 t21824)))))
(.right false 188750000000000000000000000
(.left true 2804796142578125000000000000
(.left false 921875000000000000000000000
(.right false 94375000000000000000000000
(.stop 47 t23451 t21933)
(.stop 47 t23451 t21934))
(.right false 94375000000000000000000000
(.stop 47 t23452 t21933)
(.stop 47 t23452 t21934)))
(.left false 921875000000000000000000000
(.left true 2859763488769531250000000000
(.stop 47 t23453 t21781)
(.stop 47 t23454 t21781))
(.left true 2859763488769531250000000000
(.stop 47 t23455 t21781)
(.stop 47 t23456 t21781))))
(.left true 2804796142578125000000000000
(.right false 283125000000000000000000000
(.left false 921875000000000000000000000
(.stop 47 t23451 t21823)
(.stop 63 t23452 t21823))
(.left false 921875000000000000000000000
(.stop 63 t23451 t21824)
(.left true 2750410461425781250000000000
(.stop 47 t23457 t21824)
(.stop 47 t23458 t21824))))
(.right false 283125000000000000000000000
(.left false 921875000000000000000000000
(.stop 47 t23459 t21823)
(.stop 63 t23460 t21823))
(.left false 921875000000000000000000000
(.stop 47 t23459 t21824)
(.stop 95 t23460 t21824)))))))
(.left true 2696606445312500000000000000
(.right false 188750000000000000000000000
(.left false 968750000000000000000000000
(.left true 2590743408203125000000000000
(.left false 953125000000000000000000000
(.right false 94375000000000000000000000
(.stop 47 t23461 t21933)
(.stop 47 t23461 t21934))
(.right false 94375000000000000000000000
(.stop 47 t23462 t21933)
(.stop 47 t23462 t21934)))
(.left false 953125000000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t23463 t21933)
(.stop 63 t23463 t21934))
(.right false 94375000000000000000000000
(.stop 63 t23464 t21933)
(.stop 95 t23464 t21934))))
(.left true 2590743408203125000000000000
(.left false 984375000000000000000000000
(.right false 94375000000000000000000000
(.stop 47 t23465 t21933)
(.stop 47 t23465 t21934))
(.right false 94375000000000000000000000
(.stop 47 t23466 t21933)
(.stop 63 t23466 t21934)))
(.left false 984375000000000000000000000
(.right false 94375000000000000000000000
(.stop 95 t23467 t21933)
(.left true 2643384094238281250000000000
(.stop 47 t23468 t21934)
(.stop 47 t23469 t21934)))
(.right false 94375000000000000000000000
(.left true 2643384094238281250000000000
(.stop 47 t23470 t21933)
(.stop 47 t23471 t21933))
(.left true 2643384094238281250000000000
(.stop 47 t23470 t21934)
(.stop 47 t23471 t21934))))))
(.left false 968750000000000000000000000
(.left true 2590743408203125000000000000
(.right false 283125000000000000000000000
(.left false 953125000000000000000000000
(.stop 47 t23461 t21823)
(.stop 63 t23462 t21823))
(.left false 953125000000000000000000000
(.stop 63 t23461 t21824)
(.stop 63 t23462 t21824)))
(.right false 283125000000000000000000000
(.left false 953125000000000000000000000
(.left true 2643384094238281250000000000
(.stop 47 t23472 t21823)
(.stop 47 t23473 t21823))
(.left true 2643384094238281250000000000
(.stop 47 t23474 t21823)
(.stop 47 t23475 t21823)))
(.left false 953125000000000000000000000
(.left true 2643384094238281250000000000
(.stop 47 t23472 t21824)
(.stop 47 t23473 t21824))
(.left true 2643384094238281250000000000
(.stop 47 t23474 t21824)
(.stop 63 t23475 t21824)))))
(.left true 2590743408203125000000000000
(.right false 283125000000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t23465 t21823)
(.stop 63 t23466 t21823))
(.left false 984375000000000000000000000
(.stop 63 t23465 t21824)
(.stop 95 t23466 t21824)))
(.right false 283125000000000000000000000
(.left false 984375000000000000000000000
(.left true 2643384094238281250000000000
(.stop 47 t23468 t21823)
(.stop 47 t23469 t21823))
(.left true 2643384094238281250000000000
(.stop 47 t23470 t21823)
(.stop 63 t23471 t21823)))
(.left false 984375000000000000000000000
(.left true 2643384094238281250000000000
(.stop 63 t23468 t21824)
(.stop 63 t23469 t21824))
(.left true 2643384094238281250000000000
(.stop 63 t23470 t21824)
(.stop 63 t23471 t21824)))))))
(.left false 968750000000000000000000000
(.right false 188750000000000000000000000
(.left true 2804796142578125000000000000
(.left false 953125000000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t23476 t21933)
(.stop 63 t23476 t21934))
(.right false 94375000000000000000000000
(.stop 63 t23477 t21933)
(.left true 2750410461425781250000000000
(.stop 47 t23478 t21934)
(.stop 47 t23479 t21934))))
(.left false 953125000000000000000000000
(.left true 2859763488769531250000000000
(.stop 63 t23480 t21781)
(.stop 47 t23481 t21781))
(.left true 2859763488769531250000000000
(.right false 94375000000000000000000000
(.stop 47 t23482 t21933)
(.stop 47 t23482 t21934))
(.stop 63 t23483 t21781))))
(.left true 2804796142578125000000000000
(.right false 283125000000000000000000000
(.left false 953125000000000000000000000
(.left true 2750410461425781250000000000
(.stop 47 t23484 t21823)
(.stop 47 t23485 t21823))
(.left true 2750410461425781250000000000
(.stop 47 t23478 t21823)
(.stop 47 t23479 t21823)))
(.left false 953125000000000000000000000
(.left true 2750410461425781250000000000
(.stop 47 t23484 t21824)
(.stop 47 t23485 t21824))
(.left true 2750410461425781250000000000
(.stop 63 t23478 t21824)
(.stop 63 t23479 t21824))))
(.left false 953125000000000000000000000
(.right false 283125000000000000000000000
(.left true 2859763488769531250000000000
(.stop 47 t23480 t21823)
(.stop 47 t23481 t21823))
(.left true 2859763488769531250000000000
(.stop 47 t23480 t21824)
(.stop 47 t23481 t21824)))
(.right false 283125000000000000000000000
(.left true 2859763488769531250000000000
(.stop 47 t23482 t21823)
(.stop 47 t23483 t21823))
(.left true 2859763488769531250000000000
(.stop 47 t23482 t21824)
(.stop 47 t23483 t21824))))))
(.right false 188750000000000000000000000
(.left true 2804796142578125000000000000
(.left false 984375000000000000000000000
(.right false 94375000000000000000000000
(.left true 2750410461425781250000000000
(.stop 47 t23486 t21933)
(.stop 47 t23487 t21933))
(.left true 2750410461425781250000000000
(.stop 47 t23486 t21934)
(.stop 47 t23487 t21934)))
(.right false 94375000000000000000000000
(.left true 2750410461425781250000000000
(.stop 47 t23488 t21933)
(.stop 47 t23489 t21933))
(.left true 2750410461425781250000000000
(.stop 47 t23488 t21934)
(.stop 47 t23489 t21934))))
(.left false 984375000000000000000000000
(.left true 2859763488769531250000000000
(.right false 94375000000000000000000000
(.stop 47 t23490 t21933)
(.stop 47 t23490 t21934))
(.right false 94375000000000000000000000
(.stop 47 t23491 t21933)
(.stop 47 t23491 t21934)))
(.left true 2859763488769531250000000000
(.right false 94375000000000000000000000
(.stop 47 t23492 t21933)
(.stop 47 t23492 t21934))
(.right false 94375000000000000000000000
(.stop 47 t23493 t21933)
(.stop 47 t23493 t21934)))))
(.left true 2804796142578125000000000000
(.right false 283125000000000000000000000
(.left false 984375000000000000000000000
(.left true 2750410461425781250000000000
(.stop 63 t23486 t21823)
(.stop 63 t23487 t21823))
(.left true 2750410461425781250000000000
(.stop 63 t23488 t21823)
(.stop 63 t23489 t21823)))
(.left false 984375000000000000000000000
(.left true 2750410461425781250000000000
(.stop 63 t23486 t21824)
(.stop 63 t23487 t21824))
(.left true 2750410461425781250000000000
(.stop 95 t23488 t21824)
(.stop 95 t23489 t21824))))
(.left false 984375000000000000000000000
(.right false 283125000000000000000000000
(.left true 2859763488769531250000000000
(.stop 47 t23490 t21823)
(.stop 47 t23491 t21823))
(.left true 2859763488769531250000000000
(.stop 63 t23490 t21824)
(.stop 47 t23491 t21824)))
(.right false 283125000000000000000000000
(.left true 2859763488769531250000000000
(.stop 63 t23492 t21823)
(.stop 47 t23493 t21823))
(.left true 2859763488769531250000000000
(.stop 63 t23492 t21824)
(.stop 63 t23493 t21824))))))))))
(.left true 2487207031250000000000000000
(.left false 937500000000000000000000000
(.right false 566250000000000000000000000
(.left true 2287114257812500000000000000
(.left false 906250000000000000000000000
(.left true 2190557861328125000000000000
(.stop 47 t23494 t21783)
(.stop 47 t23495 t21783))
(.left true 2190557861328125000000000000
(.stop 47 t23418 t21783)
(.stop 47 t23419 t21783)))
(.left false 906250000000000000000000000
(.left true 2385997314453125000000000000
(.right false 471875000000000000000000000
(.stop 47 t23420 t22145)
(.stop 47 t23420 t22146))
(.right false 471875000000000000000000000
(.stop 63 t23421 t22145)
(.stop 63 t23421 t22146)))
(.left true 2385997314453125000000000000
(.right false 471875000000000000000000000
(.stop 47 t23422 t22145)
(.stop 47 t23422 t22146))
(.right false 471875000000000000000000000
(.stop 63 t23423 t22145)
(.stop 95 t23423 t22146)))))
(.left true 2287114257812500000000000000
(.left false 906250000000000000000000000
(.left true 2190557861328125000000000000
(.stop 47 t23494 t21784)
(.stop 63 t23495 t21784))
(.left true 2190557861328125000000000000
(.stop 47 t23418 t21784)
(.stop 63 t23419 t21784)))
(.left false 906250000000000000000000000
(.left true 2385997314453125000000000000
(.right false 660625000000000000000000000
(.stop 47 t23420 t23404)
(.stop 47 t23420 t23405))
(.right false 660625000000000000000000000
(.stop 95 t23421 t23404)
(.right true 176250000000000000000000000
(.stop 63 t23421 t22149)
(.stop 31 t23421 t22006))))
(.left true 2385997314453125000000000000
(.right false 660625000000000000000000000
(.stop 47 t23422 t23404)
(.stop 63 t23422 t23405))
(.right false 660625000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t23423 t22148)
(.stop 31 t23423 t22005))
(.right true 176250000000000000000000000
(.stop 63 t23423 t22149)
(.stop 31 t23423 t22006)))))))
(.right false 566250000000000000000000000
(.left true 2287114257812500000000000000
(.left false 968750000000000000000000000
(.left true 2190557861328125000000000000
(.stop 47 t23426 t21783)
(.stop 63 t23427 t21783))
(.left true 2190557861328125000000000000
(.stop 47 t23428 t21783)
(.stop 63 t23429 t21783)))
(.left false 968750000000000000000000000
(.left true 2385997314453125000000000000
(.right false 471875000000000000000000000
(.stop 47 t23430 t22145)
(.stop 47 t23430 t22146))
(.right false 471875000000000000000000000
(.stop 95 t23431 t22145)
(.left false 953125000000000000000000000
(.stop 63 t23496 t22146)
(.stop 63 t23497 t22146))))
(.left true 2385997314453125000000000000
(.right false 471875000000000000000000000
(.stop 47 t23432 t22145)
(.stop 63 t23432 t22146))
(.right false 471875000000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t23433 t22145)
(.stop 63 t23434 t22145))
(.left false 984375000000000000000000000
(.stop 63 t23433 t22146)
(.stop 63 t23434 t22146))))))
(.left true 2287114257812500000000000000
(.left false 968750000000000000000000000
(.left true 2190557861328125000000000000
(.stop 47 t23426 t21784)
(.stop 63 t23427 t21784))
(.left true 2190557861328125000000000000
(.stop 47 t23428 t21784)
(.stop 95 t23429 t21784)))
(.left false 968750000000000000000000000
(.left true 2385997314453125000000000000
(.right false 660625000000000000000000000
(.stop 63 t23430 t23404)
(.stop 63 t23430 t23405))
(.right false 660625000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t23431 t22148)
(.stop 31 t23431 t22005))
(.right true 176250000000000000000000000
(.stop 95 t23431 t22149)
(.stop 31 t23431 t22006))))
(.left true 2385997314453125000000000000
(.right false 660625000000000000000000000
(.stop 63 t23432 t23404)
(.stop 63 t23432 t23405))
(.right false 660625000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t23435 t22148)
(.stop 31 t23435 t22005))
(.right true 176250000000000000000000000
(.stop 95 t23435 t22149)
(.stop 31 t23435 t22006))))))))
(.left false 937500000000000000000000000
(.left true 2696606445312500000000000000
(.right false 566250000000000000000000000
(.left false 906250000000000000000000000
(.left true 2590743408203125000000000000
(.right false 471875000000000000000000000
(.left false 890625000000000000000000000
(.stop 47 t23436 t22145)
(.stop 63 t23437 t22145))
(.left false 890625000000000000000000000
(.stop 63 t23436 t22146)
(.stop 63 t23437 t22146)))
(.right false 471875000000000000000000000
(.left false 890625000000000000000000000
(.stop 47 t23438 t22145)
(.stop 63 t23439 t22145))
(.left false 890625000000000000000000000
(.stop 63 t23438 t22146)
(.stop 95 t23439 t22146))))
(.left true 2590743408203125000000000000
(.right false 471875000000000000000000000
(.left false 921875000000000000000000000
(.stop 63 t23440 t22145)
(.stop 63 t23441 t22145))
(.left false 921875000000000000000000000
(.stop 63 t23440 t22146)
(.stop 127 t23441 t22146)))
(.right false 471875000000000000000000000
(.left false 921875000000000000000000000
(.stop 95 t23442 t22145)
(.left true 2643384094238281250000000000
(.stop 47 t23445 t22145)
(.stop 47 t23446 t22145)))
(.left false 921875000000000000000000000
(.left true 2643384094238281250000000000
(.stop 47 t23498 t22146)
(.stop 63 t23499 t22146))
(.left true 2643384094238281250000000000
(.stop 63 t23445 t22146)
(.stop 63 t23446 t22146))))))
(.left false 906250000000000000000000000
(.left true 2590743408203125000000000000
(.right false 660625000000000000000000000
(.left false 890625000000000000000000000
(.stop 63 t23436 t23404)
(.stop 95 t23437 t23404))
(.left false 890625000000000000000000000
(.stop 95 t23436 t23405)
(.right true 176250000000000000000000000
(.stop 63 t23437 t22149)
(.stop 23 t23437 t22006))))
(.right false 660625000000000000000000000
(.left false 890625000000000000000000000
(.stop 95 t23438 t23404)
(.left true 2643384094238281250000000000
(.stop 47 t23500 t23404)
(.stop 63 t23501 t23404)))
(.left false 890625000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t23438 t22149)
(.stop 23 t23438 t22006))
(.right true 176250000000000000000000000
(.stop 63 t23439 t22149)
(.stop 23 t23439 t22006)))))
(.left true 2590743408203125000000000000
(.right false 660625000000000000000000000
(.left false 921875000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t23440 t22148)
(.stop 31 t23440 t22005))
(.right true 176250000000000000000000000
(.stop 63 t23441 t22148)
(.stop 31 t23441 t22005)))
(.right true 176250000000000000000000000
(.left false 921875000000000000000000000
(.stop 63 t23440 t22149)
(.stop 63 t23441 t22149))
(.stop 31 t23502 t22006)))
(.right false 660625000000000000000000000
(.left false 921875000000000000000000000
(.left true 2643384094238281250000000000
(.stop 63 t23498 t23404)
(.stop 63 t23499 t23404))
(.left true 2643384094238281250000000000
(.stop 63 t23445 t23404)
(.stop 95 t23446 t23404)))
(.left false 921875000000000000000000000
(.right true 176250000000000000000000000
(.left true 2643384094238281250000000000
(.stop 47 t23498 t22149)
(.stop 47 t23499 t22149))
(.stop 23 t23442 t22006))
(.right true 176250000000000000000000000
(.left true 2643384094238281250000000000
(.stop 63 t23445 t22149)
(.stop 63 t23446 t22149))
(.stop 23 t23443 t22006)))))))
(.right false 566250000000000000000000000
(.left false 906250000000000000000000000
(.left true 2804796142578125000000000000
(.right false 471875000000000000000000000
(.left false 890625000000000000000000000
(.stop 47 t23447 t22145)
(.stop 63 t23448 t22145))
(.left false 890625000000000000000000000
(.stop 63 t23447 t22146)
(.stop 95 t23448 t22146)))
(.right false 471875000000000000000000000
(.left false 890625000000000000000000000
(.stop 47 t23449 t22145)
(.stop 47 t23450 t22145))
(.left false 890625000000000000000000000
(.stop 47 t23449 t22146)
(.stop 63 t23450 t22146))))
(.left true 2804796142578125000000000000
(.right false 471875000000000000000000000
(.left false 921875000000000000000000000
(.stop 95 t23451 t22145)
(.left true 2750410461425781250000000000
(.stop 47 t23457 t22145)
(.stop 47 t23458 t22145)))
(.left false 921875000000000000000000000
(.left true 2750410461425781250000000000
(.stop 47 t23503 t22146)
(.stop 47 t23504 t22146))
(.left true 2750410461425781250000000000
(.stop 63 t23457 t22146)
(.stop 63 t23458 t22146))))
(.right false 471875000000000000000000000
(.left false 921875000000000000000000000
(.stop 63 t23459 t22145)
(.left true 2859763488769531250000000000
(.stop 47 t23455 t22145)
(.stop 47 t23456 t22145)))
(.left false 921875000000000000000000000
(.left true 2859763488769531250000000000
(.stop 47 t23453 t22146)
(.stop 47 t23454 t22146))
(.left true 2859763488769531250000000000
(.stop 47 t23455 t22146)
(.stop 47 t23456 t22146))))))
(.left false 906250000000000000000000000
(.left true 2804796142578125000000000000
(.right false 660625000000000000000000000
(.left false 890625000000000000000000000
(.stop 63 t23447 t23404)
(.left true 2750410461425781250000000000
(.stop 47 t23505 t23404)
(.stop 47 t23506 t23404)))
(.left false 890625000000000000000000000
(.left true 2750410461425781250000000000
(.stop 47 t23507 t23405)
(.stop 47 t23508 t23405))
(.left true 2750410461425781250000000000
(.stop 63 t23505 t23405)
(.stop 63 t23506 t23405))))
(.right false 660625000000000000000000000
(.left false 890625000000000000000000000
(.stop 47 t23449 t23404)
(.stop 95 t23450 t23404))
(.left false 890625000000000000000000000
(.stop 63 t23449 t23405)
(.left true 2859763488769531250000000000
(.stop 47 t23509 t23405)
(.stop 47 t23510 t23405)))))
(.left true 2804796142578125000000000000
(.right false 660625000000000000000000000
(.left false 921875000000000000000000000
(.left true 2750410461425781250000000000
(.stop 63 t23503 t23404)
(.stop 63 t23504 t23404))
(.left true 2750410461425781250000000000
(.stop 63 t23457 t23404)
(.stop 63 t23458 t23404)))
(.left false 921875000000000000000000000
(.left true 2750410461425781250000000000
(.stop 95 t23503 t23405)
(.stop 63 t23504 t23405))
(.left true 2750410461425781250000000000
(.right true 176250000000000000000000000
(.stop 63 t23457 t22149)
(.stop 23 t23457 t22006))
(.right true 176250000000000000000000000
(.stop 63 t23458 t22149)
(.stop 23 t23458 t22006)))))
(.right false 660625000000000000000000000
(.left false 921875000000000000000000000
(.left true 2859763488769531250000000000
(.stop 47 t23453 t23404)
(.stop 47 t23454 t23404))
(.left true 2859763488769531250000000000
(.stop 63 t23455 t23404)
(.stop 47 t23456 t23404)))
(.left false 921875000000000000000000000
(.left true 2859763488769531250000000000
(.stop 63 t23453 t23405)
(.stop 47 t23454 t23405))
(.left true 2859763488769531250000000000
(.stop 95 t23455 t23405)
(.stop 63 t23456 t23405))))))))
(.left true 2696606445312500000000000000
(.right false 566250000000000000000000000
(.left false 968750000000000000000000000
(.left true 2590743408203125000000000000
(.right false 471875000000000000000000000
(.left false 953125000000000000000000000
(.stop 95 t23461 t22145)
(.stop 127 t23462 t22145))
(.left false 953125000000000000000000000
(.left true 2538684387207031250000000000
(.stop 47 t23511 t22146)
(.stop 63 t23512 t22146))
(.left true 2538684387207031250000000000
(.stop 47 t23513 t22146)
(.stop 63 t23514 t22146))))
(.right false 471875000000000000000000000
(.left false 953125000000000000000000000
(.left true 2643384094238281250000000000
(.stop 63 t23472 t22145)
(.stop 63 t23473 t22145))
(.left true 2643384094238281250000000000
(.stop 63 t23474 t22145)
(.stop 63 t23475 t22145)))
(.left false 953125000000000000000000000
(.left true 2643384094238281250000000000
(.stop 63 t23472 t22146)
(.stop 63 t23473 t22146))
(.left true 2643384094238281250000000000
(.stop 63 t23474 t22146)
(.stop 159 t23475 t22146)))))
(.left true 2590743408203125000000000000
(.right false 471875000000000000000000000
(.left false 984375000000000000000000000
(.left true 2538684387207031250000000000
(.stop 47 t23515 t22145)
(.stop 63 t23516 t22145))
(.left true 2538684387207031250000000000
(.stop 47 t23517 t22145)
(.stop 63 t23518 t22145)))
(.left false 984375000000000000000000000
(.left true 2538684387207031250000000000
(.stop 63 t23515 t22146)
(.stop 63 t23516 t22146))
(.right true 176250000000000000000000000
(.stop 95 t23466 t22004)
(.stop 31 t23466 t21890))))
(.right false 471875000000000000000000000
(.left false 984375000000000000000000000
(.left true 2643384094238281250000000000
(.stop 63 t23468 t22145)
(.stop 95 t23469 t22145))
(.left true 2643384094238281250000000000
(.stop 63 t23470 t22145)
(.right true 176250000000000000000000000
(.stop 63 t23471 t22003)
(.stop 31 t23471 t21889))))
(.left false 984375000000000000000000000
(.left true 2643384094238281250000000000
(.stop 95 t23468 t22146)
(.right true 176250000000000000000000000
(.stop 63 t23469 t22004)
(.stop 31 t23469 t21890)))
(.left true 2643384094238281250000000000
(.right true 176250000000000000000000000
(.stop 63 t23470 t22004)
(.stop 31 t23470 t21890))
(.right true 176250000000000000000000000
(.stop 63 t23471 t22004)
(.stop 31 t23471 t21890)))))))
(.left false 968750000000000000000000000
(.left true 2590743408203125000000000000
(.right false 660625000000000000000000000
(.left false 953125000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t23461 t22148)
(.stop 31 t23461 t22005))
(.right true 176250000000000000000000000
(.stop 63 t23462 t22148)
(.stop 31 t23462 t22005)))
(.right true 176250000000000000000000000
(.left false 953125000000000000000000000
(.stop 95 t23461 t22149)
(.stop 95 t23462 t22149))
(.stop 31 t23519 t22006)))
(.right false 660625000000000000000000000
(.left false 953125000000000000000000000
(.left true 2643384094238281250000000000
(.stop 95 t23472 t23404)
(.right true 176250000000000000000000000
(.stop 63 t23473 t22148)
(.stop 23 t23473 t22005)))
(.right true 176250000000000000000000000
(.left true 2643384094238281250000000000
(.stop 63 t23474 t22148)
(.stop 63 t23475 t22148))
(.stop 31 t23464 t22005)))
(.left false 953125000000000000000000000
(.right true 176250000000000000000000000
(.left true 2643384094238281250000000000
(.stop 63 t23472 t22149)
(.stop 63 t23473 t22149))
(.stop 23 t23463 t22006))
(.right true 176250000000000000000000000
(.left true 2643384094238281250000000000
(.stop 63 t23474 t22149)
(.stop 63 t23475 t22149))
(.stop 23 t23464 t22006)))))
(.left true 2590743408203125000000000000
(.right false 660625000000000000000000000
(.left false 984375000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t23465 t22148)
(.stop 31 t23465 t22005))
(.right true 176250000000000000000000000
(.stop 95 t23466 t22148)
(.stop 31 t23466 t22005)))
(.right true 176250000000000000000000000
(.left false 984375000000000000000000000
(.left true 2538684387207031250000000000
(.stop 47 t23515 t22149)
(.stop 63 t23516 t22149))
(.left true 2538684387207031250000000000
(.stop 63 t23517 t22149)
(.stop 63 t23518 t22149)))
(.stop 31 t23520 t22006)))
(.right false 660625000000000000000000000
(.left false 984375000000000000000000000
(.right true 176250000000000000000000000
(.left true 2643384094238281250000000000
(.stop 63 t23468 t22148)
(.stop 63 t23469 t22148))
(.stop 31 t23467 t22005))
(.right true 176250000000000000000000000
(.left true 2643384094238281250000000000
(.stop 63 t23470 t22148)
(.stop 95 t23471 t22148))
(.stop 31 t23521 t22005)))
(.left false 984375000000000000000000000
(.right true 176250000000000000000000000
(.left true 2643384094238281250000000000
(.stop 63 t23468 t22149)
(.stop 95 t23469 t22149))
(.stop 23 t23467 t22006))
(.right true 176250000000000000000000000
(.left true 2643384094238281250000000000
(.stop 63 t23470 t22149)
(.stop 127 t23471 t22149))
(.stop 23 t23521 t22006)))))))
(.right false 566250000000000000000000000
(.left false 968750000000000000000000000
(.left true 2804796142578125000000000000
(.right false 471875000000000000000000000
(.left false 953125000000000000000000000
(.left true 2750410461425781250000000000
(.stop 63 t23484 t22145)
(.stop 63 t23485 t22145))
(.left true 2750410461425781250000000000
(.stop 63 t23478 t22145)
(.stop 63 t23479 t22145)))
(.left false 953125000000000000000000000
(.left true 2750410461425781250000000000
(.stop 63 t23484 t22146)
(.stop 63 t23485 t22146))
(.left true 2750410461425781250000000000
(.right true 176250000000000000000000000
(.stop 63 t23478 t22004)
(.stop 23 t23478 t21890))
(.right true 176250000000000000000000000
(.stop 63 t23479 t22004)
(.stop 23 t23479 t21890)))))
(.right false 471875000000000000000000000
(.left false 953125000000000000000000000
(.left true 2859763488769531250000000000
(.stop 47 t23480 t22145)
(.stop 47 t23481 t22145))
(.left true 2859763488769531250000000000
(.stop 63 t23482 t22145)
(.stop 47 t23483 t22145)))
(.left false 953125000000000000000000000
(.left true 2859763488769531250000000000
(.stop 63 t23480 t22146)
(.stop 47 t23481 t22146))
(.left true 2859763488769531250000000000
(.stop 95 t23482 t22146)
(.stop 63 t23483 t22146)))))
(.left true 2804796142578125000000000000
(.right false 471875000000000000000000000
(.left false 984375000000000000000000000
(.left true 2750410461425781250000000000
(.stop 127 t23486 t22145)
(.stop 95 t23487 t22145))
(.left true 2750410461425781250000000000
(.right true 176250000000000000000000000
(.stop 63 t23488 t22003)
(.stop 31 t23488 t21889))
(.right true 176250000000000000000000000
(.stop 63 t23489 t22003)
(.stop 31 t23489 t21889))))
(.left false 984375000000000000000000000
(.left true 2750410461425781250000000000
(.right true 176250000000000000000000000
(.stop 63 t23486 t22004)
(.stop 31 t23486 t21890))
(.right true 176250000000000000000000000
(.stop 63 t23487 t22004)
(.stop 23 t23487 t21890)))
(.left true 2750410461425781250000000000
(.right true 176250000000000000000000000
(.stop 63 t23488 t22004)
(.stop 31 t23488 t21890))
(.right true 176250000000000000000000000
(.stop 63 t23489 t22004)
(.stop 23 t23489 t21890)))))
(.right false 471875000000000000000000000
(.left false 984375000000000000000000000
(.left true 2859763488769531250000000000
(.stop 95 t23490 t22145)
(.stop 63 t23491 t22145))
(.left true 2859763488769531250000000000
(.right true 176250000000000000000000000
(.stop 63 t23492 t22003)
(.stop 31 t23492 t21889))
(.stop 95 t23493 t22145)))
(.left false 984375000000000000000000000
(.left true 2859763488769531250000000000
(.right true 176250000000000000000000000
(.stop 63 t23490 t22004)
(.stop 23 t23490 t21890))
(.stop 95 t23491 t22146))
(.left true 2859763488769531250000000000
(.right true 176250000000000000000000000
(.stop 63 t23492 t22004)
(.stop 23 t23492 t21890))
(.right true 176250000000000000000000000
(.stop 63 t23493 t22004)
(.stop 23 t23493 t21890)))))))
(.left false 968750000000000000000000000
(.left true 2804796142578125000000000000
(.right false 660625000000000000000000000
(.left false 953125000000000000000000000
(.left true 2750410461425781250000000000
(.right true 176250000000000000000000000
(.stop 63 t23484 t22148)
(.stop 23 t23484 t22005))
(.right true 176250000000000000000000000
(.stop 63 t23485 t22148)
(.stop 23 t23485 t22005)))
(.left true 2750410461425781250000000000
(.right true 176250000000000000000000000
(.stop 63 t23478 t22148)
(.stop 23 t23478 t22005))
(.right true 176250000000000000000000000
(.stop 63 t23479 t22148)
(.stop 23 t23479 t22005))))
(.left false 953125000000000000000000000
(.right true 176250000000000000000000000
(.left true 2750410461425781250000000000
(.stop 63 t23484 t22149)
(.stop 63 t23485 t22149))
(.stop 23 t23476 t22006))
(.right true 176250000000000000000000000
(.left true 2750410461425781250000000000
(.stop 63 t23478 t22149)
(.stop 63 t23479 t22149))
(.stop 23 t23477 t22006))))
(.right false 660625000000000000000000000
(.left false 953125000000000000000000000
(.left true 2859763488769531250000000000
(.stop 95 t23480 t23404)
(.stop 63 t23481 t23404))
(.left true 2859763488769531250000000000
(.right true 176250000000000000000000000
(.stop 63 t23482 t22148)
(.stop 23 t23482 t22005))
(.stop 95 t23483 t23404)))
(.left false 953125000000000000000000000
(.left true 2859763488769531250000000000
(.right true 176250000000000000000000000
(.stop 63 t23480 t22149)
(.stop 23 t23480 t22006))
(.stop 95 t23481 t23405))
(.left true 2859763488769531250000000000
(.right true 176250000000000000000000000
(.stop 63 t23482 t22149)
(.stop 23 t23482 t22006))
(.right true 176250000000000000000000000
(.stop 63 t23483 t22149)
(.stop 23 t23483 t22006))))))
(.left true 2804796142578125000000000000
(.right false 660625000000000000000000000
(.left false 984375000000000000000000000
(.left true 2750410461425781250000000000
(.right true 176250000000000000000000000
(.stop 63 t23486 t22148)
(.stop 23 t23486 t22005))
(.right true 176250000000000000000000000
(.stop 63 t23487 t22148)
(.stop 23 t23487 t22005)))
(.left true 2750410461425781250000000000
(.right true 176250000000000000000000000
(.stop 95 t23488 t22148)
(.stop 23 t23488 t22005))
(.right true 176250000000000000000000000
(.stop 95 t23489 t22148)
(.stop 23 t23489 t22005))))
(.left false 984375000000000000000000000
(.right true 176250000000000000000000000
(.left true 2750410461425781250000000000
(.right true 102812500000000000000000000
(.stop 63 t23486 t22065)
(.stop 31 t23486 t22014))
(.stop 127 t23487 t22149))
(.stop 23 t23522 t22006))
(.right true 176250000000000000000000000
(.left true 2750410461425781250000000000
(.right true 102812500000000000000000000
(.stop 63 t23488 t22065)
(.stop 31 t23488 t22014))
(.right true 102812500000000000000000000
(.stop 63 t23489 t22065)
(.stop 31 t23489 t22014)))
(.stop 23 t23523 t22006))))
(.right false 660625000000000000000000000
(.left false 984375000000000000000000000
(.left true 2859763488769531250000000000
(.right true 176250000000000000000000000
(.stop 63 t23490 t22148)
(.stop 23 t23490 t22005))
(.right true 176250000000000000000000000
(.stop 63 t23491 t22148)
(.stop 23 t23491 t22005)))
(.left true 2859763488769531250000000000
(.right true 176250000000000000000000000
(.stop 95 t23492 t22148)
(.stop 23 t23492 t22005))
(.right true 176250000000000000000000000
(.stop 63 t23493 t22148)
(.stop 23 t23493 t22005))))
(.left false 984375000000000000000000000
(.left true 2859763488769531250000000000
(.right true 176250000000000000000000000
(.stop 95 t23490 t22149)
(.stop 23 t23490 t22006))
(.right true 176250000000000000000000000
(.stop 63 t23491 t22149)
(.stop 23 t23491 t22006)))
(.left true 2859763488769531250000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t23492 t22065)
(.stop 31 t23492 t22014))
(.stop 23 t23492 t22006))
(.right true 176250000000000000000000000
(.stop 95 t23493 t22149)
(.stop 23 t23493 t22006))))))))))))))
(.left true 3883203125000000000000000000
(.left false 875000000000000000000000000
(.left true 3380644531250000000000000000
(.right false 377500000000000000000000000
(.left false 812500000000000000000000000
(.left true 3143325195312500000000000000
(.right false 188750000000000000000000000
(.left false 781250000000000000000000000
(.stop 47 t23524 t21781)
(.left true 3028155517578125000000000000
(.stop 31 t23525 t21781)
(.stop 31 t23526 t21781)))
(.left false 781250000000000000000000000
(.left true 3028155517578125000000000000
(.stop 31 t23527 t21782)
(.stop 31 t23528 t21782))
(.left true 3028155517578125000000000000
(.stop 31 t23525 t21782)
(.stop 31 t23526 t21782))))
(.left false 781250000000000000000000000
(.right false 188750000000000000000000000
(.stop 31 t23529 t21781)
(.stop 31 t23529 t21782))
(.right false 188750000000000000000000000
(.stop 31 t23530 t21781)
(.stop 31 t23530 t21782))))
(.left true 3143325195312500000000000000
(.left false 843750000000000000000000000
(.right false 188750000000000000000000000
(.left true 3028155517578125000000000000
(.stop 47 t23531 t21781)
(.stop 31 t23532 t21781))
(.left true 3028155517578125000000000000
(.stop 47 t23531 t21782)
(.stop 31 t23532 t21782)))
(.right false 188750000000000000000000000
(.left true 3028155517578125000000000000
(.stop 47 t23533 t21781)
(.stop 31 t23534 t21781))
(.left true 3028155517578125000000000000
(.left false 859375000000000000000000000
(.stop 47 t23535 t21782)
(.stop 47 t23536 t21782))
(.stop 47 t23534 t21782))))
(.left false 843750000000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t23537 t21781)
(.stop 47 t23537 t21782))
(.right false 188750000000000000000000000
(.left true 3260821533203125000000000000
(.stop 31 t23538 t21781)
(.stop 31 t23539 t21781))
(.left true 3260821533203125000000000000
(.stop 31 t23538 t21782)
(.stop 31 t23539 t21782))))))
(.left false 812500000000000000000000000
(.left true 3143325195312500000000000000
(.right false 566250000000000000000000000
(.left false 781250000000000000000000000
(.left true 3028155517578125000000000000
(.stop 31 t23527 t21783)
(.stop 31 t23528 t21783))
(.left true 3028155517578125000000000000
(.stop 47 t23525 t21783)
(.stop 31 t23526 t21783)))
(.left false 781250000000000000000000000
(.left true 3028155517578125000000000000
(.stop 47 t23527 t21784)
(.stop 31 t23528 t21784))
(.left true 3028155517578125000000000000
(.stop 47 t23525 t21784)
(.stop 31 t23526 t21784))))
(.right false 566250000000000000000000000
(.left false 781250000000000000000000000
(.stop 31 t23529 t21783)
(.stop 47 t23530 t21783))
(.left false 781250000000000000000000000
(.stop 31 t23529 t21784)
(.stop 47 t23530 t21784))))
(.left true 3143325195312500000000000000
(.right false 566250000000000000000000000
(.left false 843750000000000000000000000
(.left true 3028155517578125000000000000
(.stop 47 t23531 t21783)
(.stop 47 t23532 t21783))
(.left true 3028155517578125000000000000
(.right false 471875000000000000000000000
(.stop 47 t23533 t22145)
(.stop 47 t23533 t22146))
(.stop 47 t23534 t21783)))
(.left false 843750000000000000000000000
(.left true 3028155517578125000000000000
(.right false 660625000000000000000000000
(.stop 47 t23531 t23404)
(.stop 47 t23531 t23405))
(.stop 47 t23532 t21784))
(.left true 3028155517578125000000000000
(.right false 660625000000000000000000000
(.stop 47 t23533 t23404)
(.stop 47 t23533 t23405))
(.right false 660625000000000000000000000
(.stop 47 t23534 t23404)
(.stop 47 t23534 t23405)))))
(.right false 566250000000000000000000000
(.left false 843750000000000000000000000
(.left true 3260821533203125000000000000
(.stop 31 t23540 t21783)
(.stop 31 t23541 t21783))
(.left true 3260821533203125000000000000
(.stop 31 t23538 t21783)
(.stop 31 t23539 t21783)))
(.left false 843750000000000000000000000
(.left true 3260821533203125000000000000
(.stop 31 t23540 t21784)
(.stop 31 t23541 t21784))
(.left true 3260821533203125000000000000
(.stop 47 t23538 t21784)
(.stop 31 t23539 t21784)))))))
(.right false 377500000000000000000000000
(.left false 812500000000000000000000000
(.left true 3627270507812500000000000000
(.left false 781250000000000000000000000
(.stop 31 t23542 t21779)
(.stop 31 t23543 t21779))
(.stop 31 t23544 t21779))
(.left true 3627270507812500000000000000
(.left false 843750000000000000000000000
(.stop 31 t23545 t21779)
(.left true 3502794189453125000000000000
(.stop 31 t23546 t21779)
(.stop 23 t23547 t21779)))
(.left false 843750000000000000000000000
(.stop 23 t23548 t21779)
(.stop 23 t23549 t21779))))
(.left false 812500000000000000000000000
(.left true 3627270507812500000000000000
(.right false 566250000000000000000000000
(.stop 31 t23550 t21783)
(.left false 781250000000000000000000000
(.stop 23 t23542 t21784)
(.stop 31 t23543 t21784)))
(.right false 566250000000000000000000000
(.stop 23 t23544 t21783)
(.stop 23 t23544 t21784)))
(.left true 3627270507812500000000000000
(.right false 566250000000000000000000000
(.left false 843750000000000000000000000
(.stop 31 t23545 t21783)
(.stop 31 t23551 t21783))
(.left false 843750000000000000000000000
(.stop 31 t23545 t21784)
(.stop 31 t23551 t21784)))
(.right false 566250000000000000000000000
(.stop 31 t23552 t21783)
(.stop 31 t23552 t21784))))))
(.left true 3380644531250000000000000000
(.right false 377500000000000000000000000
(.left false 937500000000000000000000000
(.left true 3143325195312500000000000000
(.left false 906250000000000000000000000
(.right false 188750000000000000000000000
(.left true 3028155517578125000000000000
(.left false 890625000000000000000000000
(.stop 47 t23553 t21781)
(.stop 47 t23554 t21781))
(.stop 47 t23555 t21781))
(.left true 3028155517578125000000000000
(.left false 890625000000000000000000000
(.stop 47 t23553 t21782)
(.stop 47 t23554 t21782))
(.stop 47 t23555 t21782)))
(.right false 188750000000000000000000000
(.left true 3028155517578125000000000000
(.left false 921875000000000000000000000
(.stop 47 t23556 t21781)
(.stop 47 t23557 t21781))
(.stop 63 t23558 t21781))
(.left true 3028155517578125000000000000
(.left false 921875000000000000000000000
(.right false 283125000000000000000000000
(.stop 47 t23556 t21823)
(.stop 47 t23556 t21824))
(.right false 283125000000000000000000000
(.stop 47 t23557 t21823)
(.stop 47 t23557 t21824)))
(.left false 921875000000000000000000000
(.stop 47 t23559 t21782)
(.stop 47 t23560 t21782)))))
(.left false 906250000000000000000000000
(.right false 188750000000000000000000000
(.left true 3260821533203125000000000000
(.stop 31 t23561 t21781)
(.stop 31 t23562 t21781))
(.left true 3260821533203125000000000000
(.stop 31 t23561 t21782)
(.stop 31 t23562 t21782)))
(.right false 188750000000000000000000000
(.left true 3260821533203125000000000000
(.stop 47 t23563 t21781)
(.stop 31 t23564 t21781))
(.left true 3260821533203125000000000000
(.stop 47 t23563 t21782)
(.stop 31 t23564 t21782)))))
(.left true 3143325195312500000000000000
(.left false 968750000000000000000000000
(.right false 188750000000000000000000000
(.left true 3028155517578125000000000000
(.left false 953125000000000000000000000
(.left true 2971443176269531250000000000
(.stop 47 t23565 t21781)
(.stop 47 t23566 t21781))
(.left true 2971443176269531250000000000
(.stop 47 t23567 t21781)
(.stop 47 t23568 t21781)))
(.left false 953125000000000000000000000
(.stop 47 t23569 t21781)
(.stop 47 t23570 t21781)))
(.left true 3028155517578125000000000000
(.left false 953125000000000000000000000
(.right false 283125000000000000000000000
(.stop 47 t23571 t21823)
(.stop 47 t23571 t21824))
(.right false 283125000000000000000000000
(.stop 63 t23572 t21823)
(.stop 63 t23572 t21824)))
(.left false 953125000000000000000000000
(.stop 47 t23569 t21782)
(.stop 63 t23570 t21782))))
(.right false 188750000000000000000000000
(.left true 3028155517578125000000000000
(.left false 984375000000000000000000000
(.left true 2971443176269531250000000000
(.stop 47 t23573 t21781)
(.stop 47 t23574 t21781))
(.left true 2971443176269531250000000000
(.stop 63 t23575 t21781)
(.stop 47 t23576 t21781)))
(.left false 984375000000000000000000000
(.stop 47 t23577 t21781)
(.stop 63 t23578 t21781)))
(.left true 3028155517578125000000000000
(.left false 984375000000000000000000000
(.right false 283125000000000000000000000
(.stop 95 t23579 t21823)
(.left true 2971443176269531250000000000
(.stop 47 t23573 t21824)
(.stop 47 t23574 t21824)))
(.right false 283125000000000000000000000
(.left true 2971443176269531250000000000
(.stop 47 t23575 t21823)
(.stop 47 t23576 t21823))
(.left true 2971443176269531250000000000
(.stop 47 t23575 t21824)
(.stop 47 t23576 t21824))))
(.left false 984375000000000000000000000
(.right false 283125000000000000000000000
(.stop 47 t23577 t21823)
(.stop 47 t23577 t21824))
(.right false 283125000000000000000000000
(.stop 47 t23578 t21823)
(.stop 47 t23578 t21824))))))
(.left false 968750000000000000000000000
(.right false 188750000000000000000000000
(.left true 3260821533203125000000000000
(.stop 47 t23580 t21781)
(.stop 31 t23581 t21781))
(.left true 3260821533203125000000000000
(.stop 47 t23580 t21782)
(.stop 31 t23581 t21782)))
(.right false 188750000000000000000000000
(.left true 3260821533203125000000000000
(.left false 984375000000000000000000000
(.stop 47 t23582 t21781)
(.stop 47 t23583 t21781))
(.stop 47 t23584 t21781))
(.left true 3260821533203125000000000000
(.left false 984375000000000000000000000
(.stop 47 t23582 t21782)
(.stop 47 t23583 t21782))
(.stop 47 t23584 t21782))))))
(.left false 937500000000000000000000000
(.left true 3143325195312500000000000000
(.right false 566250000000000000000000000
(.left false 906250000000000000000000000
(.left true 3028155517578125000000000000
(.right false 471875000000000000000000000
(.stop 63 t23585 t22145)
(.left false 890625000000000000000000000
(.stop 47 t23553 t22146)
(.stop 47 t23554 t22146)))
(.right false 471875000000000000000000000
(.stop 47 t23555 t22145)
(.stop 47 t23555 t22146)))
(.left true 3028155517578125000000000000
(.right false 471875000000000000000000000
(.left false 921875000000000000000000000
(.stop 47 t23556 t22145)
(.stop 47 t23557 t22145))
(.left false 921875000000000000000000000
(.stop 47 t23556 t22146)
(.stop 63 t23557 t22146)))
(.right false 471875000000000000000000000
(.stop 47 t23558 t22145)
(.stop 63 t23558 t22146))))
(.left false 906250000000000000000000000
(.left true 3028155517578125000000000000
(.right false 660625000000000000000000000
(.left false 890625000000000000000000000
(.stop 47 t23553 t23404)
(.stop 47 t23554 t23404))
(.left false 890625000000000000000000000
(.stop 47 t23553 t23405)
(.stop 47 t23554 t23405)))
(.right false 660625000000000000000000000
(.stop 47 t23555 t23404)
(.stop 47 t23555 t23405)))
(.left true 3028155517578125000000000000
(.right false 660625000000000000000000000
(.left false 921875000000000000000000000
(.stop 47 t23556 t23404)
(.stop 63 t23557 t23404))
(.left false 921875000000000000000000000
(.stop 63 t23556 t23405)
(.left true 2971443176269531250000000000
(.stop 47 t23586 t23405)
(.stop 47 t23587 t23405))))
(.right false 660625000000000000000000000
(.stop 95 t23558 t23404)
(.left false 921875000000000000000000000
(.stop 47 t23559 t23405)
(.stop 47 t23560 t23405))))))
(.right false 566250000000000000000000000
(.left false 906250000000000000000000000
(.left true 3260821533203125000000000000
(.stop 47 t23561 t21783)
(.stop 31 t23562 t21783))
(.left true 3260821533203125000000000000
(.stop 47 t23563 t21783)
(.stop 31 t23564 t21783)))
(.left false 906250000000000000000000000
(.left true 3260821533203125000000000000
(.stop 47 t23561 t21784)
(.stop 31 t23562 t21784))
(.left true 3260821533203125000000000000
(.right false 660625000000000000000000000
(.stop 47 t23563 t23404)
(.stop 47 t23563 t23405))
(.stop 47 t23564 t21784)))))
(.left true 3143325195312500000000000000
(.right false 566250000000000000000000000
(.left false 968750000000000000000000000
(.left true 3028155517578125000000000000
(.right false 471875000000000000000000000
(.left false 953125000000000000000000000
(.stop 63 t23571 t22145)
(.left true 2971443176269531250000000000
(.stop 47 t23567 t22145)
(.stop 47 t23568 t22145)))
(.left false 953125000000000000000000000
(.stop 95 t23571 t22146)
(.left true 2971443176269531250000000000
(.stop 47 t23567 t22146)
(.stop 47 t23568 t22146))))
(.left false 953125000000000000000000000
(.right false 471875000000000000000000000
(.stop 47 t23569 t22145)
(.stop 47 t23569 t22146))
(.right false 471875000000000000000000000
(.stop 47 t23570 t22145)
(.stop 47 t23570 t22146))))
(.left true 3028155517578125000000000000
(.right false 471875000000000000000000000
(.left false 984375000000000000000000000
(.left true 2971443176269531250000000000
(.stop 47 t23573 t22145)
(.stop 47 t23574 t22145))
(.left true 2971443176269531250000000000
(.stop 63 t23575 t22145)
(.stop 47 t23576 t22145)))
(.left false 984375000000000000000000000
(.left true 2971443176269531250000000000
(.stop 63 t23573 t22146)
(.stop 47 t23574 t22146))
(.left true 2971443176269531250000000000
(.stop 63 t23575 t22146)
(.stop 47 t23576 t22146))))
(.left false 984375000000000000000000000
(.right false 471875000000000000000000000
(.stop 47 t23577 t22145)
(.stop 47 t23577 t22146))
(.right false 471875000000000000000000000
(.stop 47 t23578 t22145)
(.stop 63 t23578 t22146)))))
(.left false 968750000000000000000000000
(.left true 3028155517578125000000000000
(.right false 660625000000000000000000000
(.left false 953125000000000000000000000
(.left true 2971443176269531250000000000
(.stop 47 t23565 t23404)
(.stop 47 t23566 t23404))
(.left true 2971443176269531250000000000
(.stop 63 t23567 t23404)
(.stop 47 t23568 t23404)))
(.left false 953125000000000000000000000
(.left true 2971443176269531250000000000
(.stop 63 t23565 t23405)
(.stop 47 t23566 t23405))
(.left true 2971443176269531250000000000
(.stop 63 t23567 t23405)
(.stop 47 t23568 t23405))))
(.right false 660625000000000000000000000
(.left false 953125000000000000000000000
(.stop 47 t23569 t23404)
(.stop 47 t23570 t23404))
(.left false 953125000000000000000000000
(.stop 47 t23569 t23405)
(.stop 63 t23570 t23405))))
(.left true 3028155517578125000000000000
(.right false 660625000000000000000000000
(.left false 984375000000000000000000000
(.left true 2971443176269531250000000000
(.stop 63 t23573 t23404)
(.stop 47 t23574 t23404))
(.left true 2971443176269531250000000000
(.right true 176250000000000000000000000
(.stop 63 t23575 t22148)
(.stop 23 t23575 t22005))
(.stop 63 t23576 t23404)))
(.left false 984375000000000000000000000
(.left true 2971443176269531250000000000
(.right true 176250000000000000000000000
(.stop 47 t23573 t22149)
(.stop 23 t23573 t22006))
(.stop 63 t23574 t23405))
(.left true 2971443176269531250000000000
(.right true 176250000000000000000000000
(.stop 63 t23575 t22149)
(.stop 23 t23575 t22006))
(.stop 63 t23576 t23405))))
(.right false 660625000000000000000000000
(.left false 984375000000000000000000000
(.stop 63 t23577 t23404)
(.stop 95 t23578 t23404))
(.left false 984375000000000000000000000
(.stop 63 t23577 t23405)
(.left true 3085449523925781250000000000
(.stop 47 t23588 t23405)
(.stop 47 t23589 t23405)))))))
(.right false 566250000000000000000000000
(.left false 968750000000000000000000000
(.left true 3260821533203125000000000000
(.left false 953125000000000000000000000
(.stop 47 t23590 t21783)
(.stop 47 t23591 t21783))
(.stop 47 t23581 t21783))
(.left true 3260821533203125000000000000
(.left false 984375000000000000000000000
(.stop 47 t23582 t21783)
(.stop 63 t23583 t21783))
(.stop 47 t23584 t21783)))
(.left false 968750000000000000000000000
(.left true 3260821533203125000000000000
(.right false 660625000000000000000000000
(.stop 47 t23580 t23404)
(.stop 47 t23580 t23405))
(.stop 47 t23581 t21784))
(.left true 3260821533203125000000000000
(.right false 660625000000000000000000000
(.left false 984375000000000000000000000
(.stop 47 t23582 t23404)
(.stop 47 t23583 t23404))
(.left false 984375000000000000000000000
(.stop 47 t23582 t23405)
(.stop 47 t23583 t23405)))
(.right false 660625000000000000000000000
(.stop 47 t23584 t23404)
(.stop 47 t23584 t23405))))))))
(.left false 937500000000000000000000000
(.right false 377500000000000000000000000
(.left true 3627270507812500000000000000
(.left false 906250000000000000000000000
(.left true 3502794189453125000000000000
(.stop 31 t23592 t21779)
(.stop 23 t23593 t21779))
(.left true 3502794189453125000000000000
(.stop 31 t23594 t21779)
(.stop 31 t23595 t21779)))
(.left false 906250000000000000000000000
(.stop 31 t23596 t21779)
(.stop 31 t23597 t21779)))
(.left true 3627270507812500000000000000
(.right false 566250000000000000000000000
(.left false 906250000000000000000000000
(.stop 31 t23598 t21783)
(.stop 47 t23599 t21783))
(.left false 906250000000000000000000000
(.stop 47 t23598 t21784)
(.left true 3502794189453125000000000000
(.stop 31 t23594 t21784)
(.stop 23 t23595 t21784))))
(.right false 566250000000000000000000000
(.left false 906250000000000000000000000
(.stop 23 t23596 t21783)
(.stop 23 t23597 t21783))
(.left false 906250000000000000000000000
(.stop 23 t23596 t21784)
(.stop 31 t23597 t21784)))))
(.right false 377500000000000000000000000
(.left true 3627270507812500000000000000
(.left false 968750000000000000000000000
(.left true 3502794189453125000000000000
(.stop 47 t23600 t21779)
(.stop 31 t23601 t21779))
(.left true 3502794189453125000000000000
(.right false 188750000000000000000000000
(.stop 31 t23602 t21781)
(.stop 31 t23602 t21782))
(.stop 31 t23603 t21779)))
(.left false 968750000000000000000000000
(.stop 31 t23604 t21779)
(.stop 47 t23605 t21779)))
(.left true 3627270507812500000000000000
(.right false 566250000000000000000000000
(.left false 968750000000000000000000000
(.left true 3502794189453125000000000000
(.stop 31 t23600 t21783)
(.stop 31 t23601 t21783))
(.left true 3502794189453125000000000000
(.stop 31 t23602 t21783)
(.stop 31 t23603 t21783)))
(.left false 968750000000000000000000000
(.left true 3502794189453125000000000000
(.stop 31 t23600 t21784)
(.stop 31 t23601 t21784))
(.left true 3502794189453125000000000000
(.stop 31 t23602 t21784)
(.stop 31 t23603 t21784))))
(.left false 968750000000000000000000000
(.right false 566250000000000000000000000
(.stop 31 t23604 t21783)
(.stop 31 t23604 t21784))
(.right false 566250000000000000000000000
(.stop 31 t23605 t21783)
(.stop 31 t23605 t21784))))))))
(.left false 875000000000000000000000000
(.left true 4422988281250000000000000000
(.right false 377500000000000000000000000
(.left false 812500000000000000000000000
(.left true 4148442382812500000000000000
(.stop 23 t23606 t21779)
(.stop 23 t23607 t21779))
(.left true 4148442382812500000000000000
(.stop 23 t23608 t21779)
(.stop 23 t23609 t21779)))
(.left false 812500000000000000000000000
(.left true 4148442382812500000000000000
(.stop 23 t23606 t21844)
(.stop 23 t23607 t21844))
(.left true 4148442382812500000000000000
(.right false 566250000000000000000000000
(.stop 23 t23608 t21783)
(.stop 23 t23608 t21784))
(.stop 23 t23609 t21844))))
(.left false 812500000000000000000000000
(.right false 377500000000000000000000000
(.stop 23 t23610 t21779)
(.left true 4706840820312500000000000000
(.stop 23 t23611 t21844)
(.stop 15 t23612 t21844)))
(.right false 377500000000000000000000000
(.left true 4706840820312500000000000000
(.stop 23 t23613 t21779)
(.stop 15 t23614 t21779))
(.left true 4706840820312500000000000000
(.stop 23 t23613 t21844)
(.stop 15 t23614 t21844)))))
(.left true 4422988281250000000000000000
(.left false 937500000000000000000000000
(.right false 377500000000000000000000000
(.left true 4148442382812500000000000000
(.stop 31 t23615 t21779)
(.stop 23 t23616 t21779))
(.left true 4148442382812500000000000000
(.left false 906250000000000000000000000
(.stop 23 t23617 t21844)
(.stop 31 t23618 t21844))
(.stop 31 t23616 t21844)))
(.right false 377500000000000000000000000
(.left true 4148442382812500000000000000
(.left false 968750000000000000000000000
(.stop 23 t23619 t21779)
(.stop 23 t23620 t21779))
(.stop 31 t23621 t21779))
(.left true 4148442382812500000000000000
(.left false 968750000000000000000000000
(.stop 31 t23619 t21844)
(.right false 566250000000000000000000000
(.stop 23 t23620 t21783)
(.stop 23 t23620 t21784)))
(.left false 968750000000000000000000000
(.stop 23 t23622 t21844)
(.stop 23 t23623 t21844)))))
(.left false 937500000000000000000000000
(.right false 377500000000000000000000000
(.left true 4706840820312500000000000000
(.stop 23 t23624 t21779)
(.stop 15 t23625 t21779))
(.left true 4706840820312500000000000000
(.stop 23 t23624 t21844)
(.stop 23 t23625 t21844)))
(.right false 377500000000000000000000000
(.left true 4706840820312500000000000000
(.stop 23 t23626 t21779)
(.stop 23 t23627 t21779))
(.left true 4706840820312500000000000000
(.stop 31 t23626 t21844)
(.stop 23 t23627 t21844)))))))))))

theorem tree01_ok : Route.test 92 359 51410042138886 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1426250000000000000000000000
(.left false 250000000000000000000000000
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t23084 t21798)
(.stop 63 t23084 t21799))
(.left true 905078125000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t23085 t21797)
(.stop 47 t23086 t21797))
(.left false 125000000000000000000000000
(.left true 1147050781250000000000000000
(.stop 31 t23087 t21797)
(.stop 31 t23088 t21797))
(.left true 1147050781250000000000000000
(.stop 31 t23089 t21797)
(.stop 31 t23090 t21797)))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t23628 t21800)
(.left true 309453125000000000000000000
(.stop 47 t23093 t21800)
(.stop 47 t23094 t21800)))
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t23091 t21801)
(.stop 63 t23092 t21801))
(.left true 309453125000000000000000000
(.stop 63 t23093 t21801)
(.stop 95 t23094 t21801))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t23085 t21800)
(.stop 63 t23086 t21800))
(.left false 125000000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t23097 t21801)
(.stop 47 t23098 t21801))
(.left true 700332031250000000000000000
(.stop 47 t23099 t21801)
(.stop 47 t23100 t21801))))
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t23087 t21800)
(.stop 31 t23088 t21800))
(.left true 1147050781250000000000000000
(.stop 47 t23089 t21800)
(.stop 31 t23090 t21800)))
(.left false 125000000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t23087 t21801)
(.stop 47 t23088 t21801))
(.left true 1147050781250000000000000000
(.stop 63 t23089 t21801)
(.left false 187500000000000000000000000
(.stop 47 t23107 t21801)
(.stop 47 t23108 t21801))))))))
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t23629 t21798)
(.left false 375000000000000000000000000
(.stop 47 t23109 t21799)
(.stop 47 t23110 t21799)))
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t23119 t21798)
(.stop 47 t23119 t21799))
(.right false 188750000000000000000000000
(.stop 47 t23120 t21798)
(.stop 47 t23120 t21799)))
(.left false 375000000000000000000000000
(.left true 1147050781250000000000000000
(.stop 31 t23121 t21797)
(.stop 31 t23122 t21797))
(.left true 1147050781250000000000000000
(.stop 47 t23123 t21797)
(.stop 47 t23124 t21797)))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 375000000000000000000000000
(.left true 309453125000000000000000000
(.stop 47 t23111 t21800)
(.stop 47 t23112 t21800))
(.left true 309453125000000000000000000
(.stop 47 t23113 t21800)
(.stop 47 t23114 t21800)))
(.left false 375000000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t23111 t21801)
(.left false 312500000000000000000000000
(.stop 63 t23115 t21801)
(.stop 63 t23116 t21801)))
(.left true 309453125000000000000000000
(.stop 63 t23113 t21801)
(.left true 402519531250000000000000000
(.stop 63 t23117 t21801)
(.stop 63 t23118 t21801)))))
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t23125 t21800)
(.stop 47 t23126 t21800))
(.left true 700332031250000000000000000
(.stop 47 t23125 t21801)
(.stop 47 t23126 t21801)))
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t23127 t21800)
(.stop 47 t23128 t21800))
(.left true 700332031250000000000000000
(.stop 47 t23127 t21801)
(.stop 47 t23128 t21801))))
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t23121 t21800)
(.stop 47 t23122 t21800))
(.left true 1147050781250000000000000000
(.stop 63 t23121 t21801)
(.left false 312500000000000000000000000
(.stop 47 t23131 t21801)
(.stop 47 t23132 t21801))))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t23123 t21800)
(.stop 47 t23124 t21800))
(.left true 1147050781250000000000000000
(.stop 63 t23123 t21801)
(.left false 437500000000000000000000000
(.stop 47 t23135 t21801)
(.stop 47 t23136 t21801)))))))))
(.left true 2915312500000000000000000000
(.left false 250000000000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left false 125000000000000000000000000
(.left true 1742675781250000000000000000
(.stop 31 t23137 t21797)
(.stop 31 t23138 t21797))
(.left true 1742675781250000000000000000
(.stop 31 t23139 t21797)
(.stop 47 t23140 t21797)))
(.left false 125000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1742675781250000000000000000
(.stop 31 t23137 t21800)
(.stop 31 t23138 t21800))
(.left true 1742675781250000000000000000
(.stop 47 t23137 t21801)
(.stop 31 t23138 t21801)))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.stop 31 t23139 t21800)
(.left false 187500000000000000000000000
(.stop 31 t23143 t21801)
(.stop 31 t23144 t21801)))
(.right false 566250000000000000000000000
(.stop 31 t23140 t21800)
(.stop 47 t23140 t21801)))))
(.right false 377500000000000000000000000
(.left false 125000000000000000000000000
(.left true 2487207031250000000000000000
(.stop 31 t23145 t21797)
(.stop 31 t23146 t21797))
(.left true 2487207031250000000000000000
(.left true 2287114257812500000000000000
(.stop 31 t23147 t21797)
(.stop 31 t23148 t21797))
(.left true 2696606445312500000000000000
(.stop 31 t23149 t21797)
(.stop 31 t23150 t21797))))
(.left false 125000000000000000000000000
(.left true 2487207031250000000000000000
(.right false 566250000000000000000000000
(.stop 31 t23145 t21800)
(.stop 31 t23145 t21801))
(.stop 31 t23146 t22176))
(.left true 2487207031250000000000000000
(.right false 566250000000000000000000000
(.stop 31 t23151 t21800)
(.stop 31 t23151 t21801))
(.stop 31 t23152 t22176)))))
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left false 375000000000000000000000000
(.left true 1742675781250000000000000000
(.stop 47 t23153 t21797)
(.right false 188750000000000000000000000
(.stop 47 t23162 t21798)
(.stop 31 t23162 t21799)))
(.left true 1742675781250000000000000000
(.right false 188750000000000000000000000
(.stop 31 t23156 t21798)
(.stop 31 t23156 t21799))
(.left false 437500000000000000000000000
(.right false 188750000000000000000000000
(.stop 31 t23157 t21798)
(.stop 31 t23157 t21799))
(.right false 188750000000000000000000000
(.stop 31 t23165 t21798)
(.stop 31 t23165 t21799)))))
(.left false 375000000000000000000000000
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.stop 31 t23153 t21800)
(.left false 312500000000000000000000000
(.stop 31 t23160 t21801)
(.stop 47 t23161 t21801)))
(.right false 566250000000000000000000000
(.stop 31 t23162 t21800)
(.left false 312500000000000000000000000
(.stop 31 t23154 t21801)
(.stop 31 t23155 t21801))))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.stop 47 t23156 t21800)
(.left false 437500000000000000000000000
(.stop 47 t23163 t21801)
(.stop 47 t23164 t21801)))
(.right false 566250000000000000000000000
(.stop 47 t23630 t21800)
(.left false 437500000000000000000000000
(.stop 31 t23157 t21801)
(.stop 31 t23165 t21801))))))
(.right false 377500000000000000000000000
(.left false 375000000000000000000000000
(.left true 2487207031250000000000000000
(.left false 312500000000000000000000000
(.stop 31 t23166 t21797)
(.left true 2287114257812500000000000000
(.stop 31 t23631 t21797)
(.stop 31 t23632 t21797)))
(.left false 312500000000000000000000000
(.stop 31 t23168 t21797)
(.left true 2696606445312500000000000000
(.stop 31 t23169 t21797)
(.stop 23 t23170 t21797))))
(.left true 2487207031250000000000000000
(.left false 437500000000000000000000000
(.left true 2287114257812500000000000000
(.stop 31 t23172 t21797)
(.stop 31 t23173 t21797))
(.left true 2287114257812500000000000000
(.stop 31 t23174 t21797)
(.stop 31 t23175 t21797)))
(.left false 437500000000000000000000000
(.left true 2696606445312500000000000000
(.stop 31 t23176 t21797)
(.stop 31 t23177 t21797))
(.left true 2696606445312500000000000000
(.stop 31 t23178 t21797)
(.stop 31 t23179 t21797)))))
(.left false 375000000000000000000000000
(.left true 2487207031250000000000000000
(.right false 566250000000000000000000000
(.stop 31 t23633 t21800)
(.stop 31 t23633 t21801))
(.right false 566250000000000000000000000
(.stop 23 t23634 t21800)
(.stop 23 t23634 t21801)))
(.left true 2487207031250000000000000000
(.right false 566250000000000000000000000
(.stop 31 t23635 t21800)
(.stop 31 t23635 t21801))
(.right false 566250000000000000000000000
(.stop 31 t23636 t21800)
(.stop 23 t23636 t21801)))))))
(.left false 250000000000000000000000000
(.left true 3883203125000000000000000000
(.right false 377500000000000000000000000
(.left false 125000000000000000000000000
(.left true 3380644531250000000000000000
(.stop 31 t23182 t21797)
(.stop 23 t23183 t21797))
(.left true 3380644531250000000000000000
(.left true 3143325195312500000000000000
(.stop 23 t23184 t21797)
(.stop 23 t23185 t21797))
(.stop 23 t23186 t21797)))
(.left false 125000000000000000000000000
(.left true 3380644531250000000000000000
(.stop 23 t23182 t22176)
(.stop 23 t23183 t22176))
(.left true 3380644531250000000000000000
(.stop 23 t23187 t22176)
(.stop 23 t23186 t22176))))
(.left false 125000000000000000000000000
(.right false 377500000000000000000000000
(.left true 4422988281250000000000000000
(.stop 23 t23188 t21797)
(.stop 23 t23189 t21797))
(.left true 4422988281250000000000000000
(.stop 23 t23188 t22176)
(.stop 23 t23189 t22176)))
(.right false 377500000000000000000000000
(.left true 4422988281250000000000000000
(.stop 23 t23190 t21797)
(.stop 23 t23191 t21797))
(.left true 4422988281250000000000000000
(.stop 23 t23190 t22176)
(.stop 23 t23191 t22176)))))
(.left true 3883203125000000000000000000
(.left false 375000000000000000000000000
(.right false 377500000000000000000000000
(.left true 3380644531250000000000000000
(.left false 312500000000000000000000000
(.stop 23 t23192 t21797)
(.stop 31 t23193 t21797))
(.left false 312500000000000000000000000
(.stop 23 t23194 t21797)
(.stop 23 t23195 t21797)))
(.left true 3380644531250000000000000000
(.stop 23 t23637 t22176)
(.stop 23 t23638 t22176)))
(.right false 377500000000000000000000000
(.left true 3380644531250000000000000000
(.left false 437500000000000000000000000
(.left true 3143325195312500000000000000
(.stop 23 t23196 t21797)
(.stop 23 t23197 t21797))
(.left true 3143325195312500000000000000
(.stop 23 t23198 t21797)
(.stop 23 t23199 t21797)))
(.left false 437500000000000000000000000
(.stop 23 t23201 t21797)
(.stop 31 t23202 t21797)))
(.left true 3380644531250000000000000000
(.right false 566250000000000000000000000
(.stop 23 t23639 t21800)
(.stop 23 t23639 t21801))
(.stop 23 t23640 t22176))))
(.left false 375000000000000000000000000
(.left true 4422988281250000000000000000
(.right false 377500000000000000000000000
(.stop 23 t23207 t21797)
(.stop 23 t23207 t22176))
(.right false 377500000000000000000000000
(.stop 23 t23208 t21797)
(.stop 15 t23208 t22176)))
(.left true 4422988281250000000000000000
(.right false 377500000000000000000000000
(.left false 437500000000000000000000000
(.stop 23 t23209 t21797)
(.stop 23 t23210 t21797))
(.stop 23 t23641 t22176))
(.right false 377500000000000000000000000
(.stop 23 t23211 t21797)
(.stop 15 t23211 t22176))))))))
(.left true 1426250000000000000000000000
(.left false 750000000000000000000000000
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t23212 t21798)
(.left false 625000000000000000000000000
(.stop 47 t23213 t21799)
(.stop 47 t23214 t21799)))
(.left true 905078125000000000000000000
(.left false 625000000000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t23223 t21798)
(.stop 47 t23223 t21799))
(.right false 188750000000000000000000000
(.stop 47 t23224 t21798)
(.stop 47 t23224 t21799)))
(.left false 625000000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t23225 t21797)
(.stop 47 t23226 t21797))
(.left true 1147050781250000000000000000
(.stop 47 t23227 t21797)
(.right false 188750000000000000000000000
(.stop 47 t23228 t21798)
(.stop 47 t23228 t21799))))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.stop 47 t23215 t21800)
(.stop 63 t23216 t21800))
(.right false 471875000000000000000000000
(.stop 47 t23214 t22170)
(.stop 63 t23214 t22171)))
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t23215 t21801)
(.stop 95 t23216 t21801))
(.left true 309453125000000000000000000
(.stop 95 t23217 t21801)
(.stop 95 t23218 t21801))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 625000000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t23229 t21800)
(.stop 47 t23230 t21800))
(.left true 700332031250000000000000000
(.stop 47 t23231 t21800)
(.stop 47 t23232 t21800)))
(.left false 625000000000000000000000000
(.left true 700332031250000000000000000
(.stop 63 t23229 t21801)
(.stop 63 t23230 t21801))
(.left true 700332031250000000000000000
(.stop 63 t23231 t21801)
(.stop 63 t23232 t21801))))
(.left false 625000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t23225 t21800)
(.stop 47 t23226 t21800))
(.left true 1147050781250000000000000000
(.stop 63 t23225 t21801)
(.left false 562500000000000000000000000
(.stop 47 t23235 t21801)
(.stop 47 t23236 t21801))))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t23227 t21800)
(.stop 47 t23228 t21800))
(.left true 1147050781250000000000000000
(.stop 63 t23227 t21801)
(.stop 63 t23228 t21801)))))))
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t23239 t21798)
(.right false 283125000000000000000000000
(.stop 47 t23239 t21802)
(.stop 63 t23239 t21803)))
(.left true 905078125000000000000000000
(.right false 188750000000000000000000000
(.left false 875000000000000000000000000
(.stop 47 t23240 t21798)
(.stop 47 t23241 t21798))
(.left false 875000000000000000000000000
(.stop 47 t23240 t21799)
(.stop 47 t23241 t21799)))
(.left false 875000000000000000000000000
(.right false 188750000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t23242 t21798)
(.stop 47 t23243 t21798))
(.left true 1147050781250000000000000000
(.stop 47 t23242 t21799)
(.stop 47 t23243 t21799)))
(.right false 188750000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t23244 t21798)
(.stop 47 t23245 t21798))
(.left true 1147050781250000000000000000
(.stop 47 t23244 t21799)
(.stop 47 t23245 t21799))))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t23239 t22170)
(.left false 875000000000000000000000000
(.stop 63 t23246 t22171)
(.stop 63 t23247 t22171)))
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t23248 t21801)
(.left true 402519531250000000000000000
(.stop 95 t23249 t21801)
(.stop 63 t23250 t21801)))
(.left true 309453125000000000000000000
(.stop 95 t23251 t21801)
(.left true 402519531250000000000000000
(.stop 95 t23642 t21801)
(.stop 63 t23643 t21801)))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t23240 t21800)
(.left true 700332031250000000000000000
(.stop 47 t23255 t21800)
(.stop 47 t23256 t21800)))
(.left false 875000000000000000000000000
(.left true 700332031250000000000000000
(.stop 63 t23253 t21801)
(.stop 63 t23254 t21801))
(.left true 700332031250000000000000000
(.stop 63 t23255 t21801)
(.stop 63 t23256 t21801))))
(.left false 875000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t23242 t21800)
(.stop 47 t23243 t21800))
(.left true 1147050781250000000000000000
(.stop 63 t23242 t21801)
(.stop 63 t23243 t21801)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t23244 t21800)
(.stop 63 t23245 t21800))
(.left true 1147050781250000000000000000
(.stop 63 t23244 t21801)
(.stop 63 t23245 t21801))))))))
(.left false 750000000000000000000000000
(.left true 2915312500000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left false 625000000000000000000000000
(.left true 1742675781250000000000000000
(.right false 188750000000000000000000000
(.stop 47 t23265 t21798)
(.stop 47 t23265 t21799))
(.left false 562500000000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t23266 t21798)
(.stop 31 t23266 t21799))
(.right false 188750000000000000000000000
(.stop 47 t23644 t21798)
(.stop 47 t23644 t21799))))
(.left true 1742675781250000000000000000
(.right false 188750000000000000000000000
(.stop 47 t23267 t21798)
(.stop 47 t23267 t21799))
(.left false 687500000000000000000000000
(.right false 188750000000000000000000000
(.left true 1914848632812500000000000000
(.stop 31 t23268 t21798)
(.stop 31 t23269 t21798))
(.stop 47 t23645 t21799))
(.right false 188750000000000000000000000
(.left true 1914848632812500000000000000
(.stop 31 t23270 t21798)
(.stop 47 t23271 t21798))
(.stop 47 t23646 t21799)))))
(.left false 625000000000000000000000000
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.stop 47 t23265 t21800)
(.left false 562500000000000000000000000
(.stop 47 t23259 t21801)
(.stop 47 t23260 t21801)))
(.right false 566250000000000000000000000
(.left false 562500000000000000000000000
(.stop 31 t23266 t21800)
(.stop 31 t23644 t21800))
(.left false 562500000000000000000000000
(.stop 31 t23266 t21801)
(.stop 47 t23644 t21801))))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.stop 63 t23267 t21800)
(.left false 687500000000000000000000000
(.stop 47 t23272 t21801)
(.stop 47 t23273 t21801)))
(.right false 566250000000000000000000000
(.left false 687500000000000000000000000
(.stop 47 t23645 t21800)
(.stop 47 t23646 t21800))
(.left false 687500000000000000000000000
(.stop 47 t23645 t21801)
(.stop 47 t23646 t21801))))))
(.left false 625000000000000000000000000
(.right false 377500000000000000000000000
(.left true 2487207031250000000000000000
(.left false 562500000000000000000000000
(.left true 2287114257812500000000000000
(.right false 188750000000000000000000000
(.stop 31 t23274 t21798)
(.stop 31 t23274 t21799))
(.right false 188750000000000000000000000
(.stop 31 t23275 t21798)
(.stop 31 t23275 t21799)))
(.left true 2287114257812500000000000000
(.right false 188750000000000000000000000
(.stop 31 t23276 t21798)
(.stop 31 t23276 t21799))
(.right false 188750000000000000000000000
(.stop 31 t23277 t21798)
(.stop 31 t23277 t21799))))
(.left false 562500000000000000000000000
(.left true 2696606445312500000000000000
(.right false 188750000000000000000000000
(.stop 31 t23278 t21798)
(.stop 23 t23278 t21799))
(.right false 188750000000000000000000000
(.stop 31 t23279 t21798)
(.stop 23 t23279 t21799)))
(.left true 2696606445312500000000000000
(.right false 188750000000000000000000000
(.stop 31 t23280 t21798)
(.stop 31 t23280 t21799))
(.right false 188750000000000000000000000
(.stop 31 t23281 t21798)
(.stop 23 t23281 t21799)))))
(.left true 2487207031250000000000000000
(.right false 566250000000000000000000000
(.left false 562500000000000000000000000
(.stop 31 t23647 t21800)
(.stop 31 t23648 t21800))
(.left false 562500000000000000000000000
(.stop 31 t23647 t21801)
(.stop 31 t23648 t21801)))
(.right false 566250000000000000000000000
(.left false 562500000000000000000000000
(.stop 23 t23649 t21800)
(.stop 31 t23650 t21800))
(.stop 31 t23651 t21801))))
(.right false 377500000000000000000000000
(.left true 2487207031250000000000000000
(.left false 687500000000000000000000000
(.left true 2287114257812500000000000000
(.right false 188750000000000000000000000
(.stop 47 t23286 t21798)
(.stop 31 t23286 t21799))
(.right false 188750000000000000000000000
(.left false 656250000000000000000000000
(.stop 31 t23288 t21798)
(.stop 47 t23289 t21798))
(.stop 31 t23287 t21799)))
(.left true 2287114257812500000000000000
(.right false 188750000000000000000000000
(.stop 47 t23290 t21798)
(.stop 31 t23290 t21799))
(.right false 188750000000000000000000000
(.left false 718750000000000000000000000
(.stop 47 t23293 t21798)
(.stop 47 t23294 t21798))
(.stop 31 t23652 t21799))))
(.left false 687500000000000000000000000
(.left true 2696606445312500000000000000
(.right false 188750000000000000000000000
(.left false 656250000000000000000000000
(.stop 31 t23297 t21798)
(.stop 31 t23298 t21798))
(.stop 31 t23653 t21799))
(.right false 188750000000000000000000000
(.left false 656250000000000000000000000
(.stop 31 t23299 t21798)
(.stop 31 t23300 t21798))
(.stop 23 t23654 t21799)))
(.left true 2696606445312500000000000000
(.right false 188750000000000000000000000
(.left false 718750000000000000000000000
(.stop 47 t23301 t21798)
(.left true 2590743408203125000000000000
(.stop 47 t23303 t21798)
(.stop 31 t23304 t21798)))
(.stop 31 t23655 t21799))
(.right false 188750000000000000000000000
(.left false 718750000000000000000000000
(.stop 47 t23305 t21798)
(.left true 2804796142578125000000000000
(.stop 31 t23306 t21798)
(.stop 31 t23307 t21798)))
(.stop 31 t23656 t21799)))))
(.left true 2487207031250000000000000000
(.right false 566250000000000000000000000
(.left false 687500000000000000000000000
(.stop 31 t23657 t21800)
(.stop 47 t23658 t21800))
(.left false 687500000000000000000000000
(.stop 31 t23657 t21801)
(.stop 31 t23658 t21801)))
(.left false 687500000000000000000000000
(.right false 566250000000000000000000000
(.stop 31 t23659 t21800)
(.stop 31 t23659 t21801))
(.right false 566250000000000000000000000
(.stop 31 t23660 t21800)
(.stop 31 t23660 t21801)))))))
(.left true 3883203125000000000000000000
(.left false 625000000000000000000000000
(.left true 3380644531250000000000000000
(.right false 377500000000000000000000000
(.left false 562500000000000000000000000
(.left true 3143325195312500000000000000
(.stop 31 t23316 t21797)
(.stop 23 t23317 t21797))
(.left true 3143325195312500000000000000
(.right false 188750000000000000000000000
(.stop 31 t23318 t21798)
(.stop 23 t23318 t21799))
(.stop 31 t23319 t21797)))
(.left false 562500000000000000000000000
(.stop 23 t23661 t22176)
(.stop 31 t23662 t22176)))
(.right false 377500000000000000000000000
(.left false 562500000000000000000000000
(.left true 3627270507812500000000000000
(.stop 23 t23320 t21797)
(.stop 23 t23321 t21797))
(.left true 3627270507812500000000000000
(.stop 23 t23322 t21797)
(.stop 23 t23323 t21797)))
(.left false 562500000000000000000000000
(.stop 23 t23663 t22176)
(.stop 23 t23664 t22176))))
(.left true 3380644531250000000000000000
(.right false 377500000000000000000000000
(.left false 687500000000000000000000000
(.left true 3143325195312500000000000000
(.right false 188750000000000000000000000
(.stop 47 t23324 t21798)
(.stop 23 t23324 t21799))
(.right false 188750000000000000000000000
(.stop 31 t23325 t21798)
(.stop 23 t23325 t21799)))
(.left true 3143325195312500000000000000
(.right false 188750000000000000000000000
(.left false 718750000000000000000000000
(.stop 31 t23326 t21798)
(.stop 31 t23327 t21798))
(.stop 23 t23665 t21799))
(.right false 188750000000000000000000000
(.stop 47 t23666 t21798)
(.stop 23 t23666 t21799))))
(.left false 687500000000000000000000000
(.left true 3143325195312500000000000000
(.stop 23 t23324 t22176)
(.stop 23 t23325 t22176))
(.left true 3143325195312500000000000000
(.stop 23 t23665 t22176)
(.stop 23 t23666 t22176))))
(.right false 377500000000000000000000000
(.left false 687500000000000000000000000
(.left true 3627270507812500000000000000
(.stop 31 t23334 t21797)
(.stop 23 t23335 t21797))
(.left true 3627270507812500000000000000
(.right false 188750000000000000000000000
(.stop 23 t23336 t21798)
(.stop 23 t23336 t21799))
(.stop 23 t23337 t21797)))
(.left false 687500000000000000000000000
(.stop 23 t23667 t22176)
(.stop 23 t23668 t22176)))))
(.left false 625000000000000000000000000
(.left true 4422988281250000000000000000
(.right false 377500000000000000000000000
(.left false 562500000000000000000000000
(.stop 23 t23338 t21797)
(.stop 23 t23339 t21797))
(.stop 23 t23669 t22176))
(.right false 377500000000000000000000000
(.left false 562500000000000000000000000
(.stop 23 t23342 t21797)
(.stop 23 t23343 t21797))
(.stop 15 t23670 t22176)))
(.left true 4422988281250000000000000000
(.right false 377500000000000000000000000
(.left false 687500000000000000000000000
(.left true 4148442382812500000000000000
(.stop 23 t23347 t21797)
(.stop 23 t23348 t21797))
(.left true 4148442382812500000000000000
(.stop 23 t23345 t21797)
(.stop 23 t23346 t21797)))
(.left false 687500000000000000000000000
(.stop 23 t23344 t22176)
(.stop 23 t23671 t22176)))
(.right false 377500000000000000000000000
(.left false 687500000000000000000000000
(.stop 23 t23349 t21797)
(.stop 23 t23350 t21797))
(.stop 23 t23672 t22176))))))
(.left true 2915312500000000000000000000
(.left true 2096328125000000000000000000
(.left false 875000000000000000000000000
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.right false 188750000000000000000000000
(.stop 95 t23351 t21798)
(.left false 812500000000000000000000000
(.stop 47 t23352 t21799)
(.stop 47 t23353 t21799)))
(.left false 812500000000000000000000000
(.right false 188750000000000000000000000
(.left true 1914848632812500000000000000
(.stop 47 t23354 t21798)
(.stop 47 t23355 t21798))
(.stop 47 t23673 t21799))
(.right false 188750000000000000000000000
(.left true 1914848632812500000000000000
(.stop 47 t23356 t21798)
(.stop 47 t23357 t21798))
(.left true 1914848632812500000000000000
(.stop 47 t23356 t21799)
(.stop 47 t23357 t21799)))))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t23352 t21800)
(.stop 47 t23353 t21800))
(.left false 812500000000000000000000000
(.stop 47 t23352 t21801)
(.stop 47 t23353 t21801)))
(.right false 566250000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t23673 t21800)
(.stop 47 t23674 t21800))
(.left false 812500000000000000000000000
(.stop 47 t23673 t21801)
(.stop 47 t23674 t21801)))))
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.right false 188750000000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t23358 t21798)
(.stop 47 t23359 t21798))
(.left false 937500000000000000000000000
(.stop 47 t23358 t21799)
(.stop 47 t23359 t21799)))
(.left false 937500000000000000000000000
(.right false 188750000000000000000000000
(.left true 1914848632812500000000000000
(.stop 47 t23360 t21798)
(.stop 47 t23361 t21798))
(.left true 1914848632812500000000000000
(.stop 47 t23360 t21799)
(.stop 47 t23361 t21799)))
(.right false 188750000000000000000000000
(.left true 1914848632812500000000000000
(.stop 47 t23362 t21798)
(.stop 47 t23363 t21798))
(.left true 1914848632812500000000000000
(.stop 47 t23362 t21799)
(.stop 47 t23363 t21799)))))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t23358 t21800)
(.stop 47 t23359 t21800))
(.left false 937500000000000000000000000
(.stop 47 t23358 t21801)
(.stop 47 t23359 t21801)))
(.right false 566250000000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t23675 t21800)
(.stop 63 t23676 t21800))
(.left false 937500000000000000000000000
(.stop 47 t23675 t21801)
(.stop 47 t23676 t21801))))))
(.left false 875000000000000000000000000
(.right false 377500000000000000000000000
(.left true 2487207031250000000000000000
(.left false 812500000000000000000000000
(.left true 2287114257812500000000000000
(.right false 188750000000000000000000000
(.left false 781250000000000000000000000
(.stop 47 t23368 t21798)
(.stop 47 t23369 t21798))
(.stop 47 t23677 t21799))
(.right false 188750000000000000000000000
(.left false 781250000000000000000000000
(.left true 2385997314453125000000000000
(.stop 47 t23370 t21798)
(.stop 47 t23371 t21798))
(.left true 2385997314453125000000000000
(.stop 47 t23372 t21798)
(.stop 47 t23373 t21798)))
(.stop 31 t23678 t21799)))
(.left true 2287114257812500000000000000
(.right false 188750000000000000000000000
(.left false 843750000000000000000000000
(.stop 47 t23374 t21798)
(.stop 47 t23375 t21798))
(.stop 47 t23679 t21799))
(.right false 188750000000000000000000000
(.left false 843750000000000000000000000
(.left true 2385997314453125000000000000
(.stop 47 t23376 t21798)
(.stop 47 t23377 t21798))
(.left true 2385997314453125000000000000
(.stop 47 t23378 t21798)
(.stop 47 t23379 t21798)))
(.stop 47 t23680 t21799))))
(.left false 812500000000000000000000000
(.left true 2696606445312500000000000000
(.right false 188750000000000000000000000
(.left false 781250000000000000000000000
(.left true 2590743408203125000000000000
(.stop 47 t23380 t21798)
(.stop 47 t23381 t21798))
(.left true 2590743408203125000000000000
(.stop 47 t23382 t21798)
(.stop 47 t23383 t21798)))
(.stop 31 t23681 t21799))
(.right false 188750000000000000000000000
(.left false 781250000000000000000000000
(.left true 2804796142578125000000000000
(.stop 47 t23384 t21798)
(.stop 31 t23385 t21798))
(.left true 2804796142578125000000000000
(.stop 47 t23386 t21798)
(.stop 47 t23387 t21798)))
(.stop 31 t23682 t21799)))
(.left true 2696606445312500000000000000
(.right false 188750000000000000000000000
(.left false 843750000000000000000000000
(.left true 2590743408203125000000000000
(.stop 63 t23388 t21798)
(.right false 94375000000000000000000000
(.stop 47 t23389 t22178)
(.stop 31 t23389 t22179)))
(.left true 2590743408203125000000000000
(.right false 94375000000000000000000000
(.stop 47 t23390 t22178)
(.stop 31 t23390 t22179))
(.right false 94375000000000000000000000
(.stop 47 t23393 t22178)
(.stop 31 t23393 t22179))))
(.stop 47 t23683 t21799))
(.right false 188750000000000000000000000
(.left false 843750000000000000000000000
(.left true 2804796142578125000000000000
(.right false 94375000000000000000000000
(.stop 47 t23394 t22178)
(.stop 31 t23394 t22179))
(.stop 47 t23395 t21798))
(.left true 2804796142578125000000000000
(.right false 94375000000000000000000000
(.stop 47 t23400 t22178)
(.stop 31 t23400 t22179))
(.left false 859375000000000000000000000
(.stop 47 t23398 t21798)
(.stop 47 t23399 t21798))))
(.stop 47 t23684 t21799)))))
(.left true 2487207031250000000000000000
(.right false 566250000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t23685 t21800)
(.stop 47 t23686 t21800))
(.left false 812500000000000000000000000
(.stop 47 t23685 t21801)
(.stop 47 t23686 t21801)))
(.left false 812500000000000000000000000
(.right false 566250000000000000000000000
(.stop 47 t23687 t21800)
(.stop 31 t23687 t21801))
(.right false 566250000000000000000000000
(.left true 2696606445312500000000000000
(.stop 31 t23683 t21800)
(.stop 31 t23684 t21800))
(.stop 31 t23688 t21801)))))
(.right false 377500000000000000000000000
(.left true 2487207031250000000000000000
(.left false 937500000000000000000000000
(.left true 2287114257812500000000000000
(.right false 188750000000000000000000000
(.left false 906250000000000000000000000
(.stop 47 t23416 t21798)
(.stop 47 t23417 t21798))
(.stop 47 t23689 t21799))
(.right false 188750000000000000000000000
(.left false 906250000000000000000000000
(.left true 2385997314453125000000000000
(.stop 47 t23420 t21798)
(.stop 63 t23421 t21798))
(.left true 2385997314453125000000000000
(.stop 47 t23422 t21798)
(.right false 94375000000000000000000000
(.stop 47 t23423 t22178)
(.stop 47 t23423 t22179))))
(.stop 47 t23690 t21799)))
(.left true 2287114257812500000000000000
(.right false 188750000000000000000000000
(.left false 968750000000000000000000000
(.stop 47 t23424 t21798)
(.stop 63 t23425 t21798))
(.stop 47 t23691 t21799))
(.right false 188750000000000000000000000
(.left false 968750000000000000000000000
(.left true 2385997314453125000000000000
(.stop 47 t23430 t21798)
(.right false 94375000000000000000000000
(.stop 47 t23431 t22178)
(.stop 47 t23431 t22179)))
(.left true 2385997314453125000000000000
(.stop 47 t23432 t21798)
(.right false 94375000000000000000000000
(.stop 47 t23435 t22178)
(.stop 47 t23435 t22179))))
(.stop 63 t23692 t21799))))
(.left false 937500000000000000000000000
(.left true 2696606445312500000000000000
(.right false 188750000000000000000000000
(.left false 906250000000000000000000000
(.left true 2590743408203125000000000000
(.right false 94375000000000000000000000
(.stop 63 t23444 t22178)
(.stop 31 t23444 t22179))
(.right false 94375000000000000000000000
(.left false 890625000000000000000000000
(.stop 47 t23438 t22178)
(.stop 47 t23439 t22178))
(.stop 31 t23693 t22179)))
(.left true 2590743408203125000000000000
(.right false 94375000000000000000000000
(.left false 921875000000000000000000000
(.stop 47 t23440 t22178)
(.stop 47 t23441 t22178))
(.stop 47 t23502 t22179))
(.right false 94375000000000000000000000
(.left false 921875000000000000000000000
(.stop 47 t23442 t22178)
(.stop 63 t23443 t22178))
(.stop 31 t23694 t22179))))
(.stop 47 t23695 t21799))
(.right false 188750000000000000000000000
(.left false 906250000000000000000000000
(.left true 2804796142578125000000000000
(.left false 890625000000000000000000000
(.right false 94375000000000000000000000
(.stop 47 t23447 t22178)
(.stop 31 t23447 t22179))
(.right false 94375000000000000000000000
(.stop 47 t23448 t22178)
(.stop 31 t23448 t22179)))
(.left false 890625000000000000000000000
(.stop 63 t23449 t21798)
(.right false 94375000000000000000000000
(.stop 47 t23450 t22178)
(.stop 31 t23450 t22179))))
(.left true 2804796142578125000000000000
(.left false 921875000000000000000000000
(.right false 94375000000000000000000000
(.stop 47 t23451 t22178)
(.stop 31 t23451 t22179))
(.right false 94375000000000000000000000
(.stop 63 t23452 t22178)
(.stop 31 t23452 t22179)))
(.left false 921875000000000000000000000
(.right false 94375000000000000000000000
(.stop 47 t23459 t22178)
(.stop 31 t23459 t22179))
(.right false 94375000000000000000000000
(.stop 47 t23460 t22178)
(.stop 31 t23460 t22179)))))
(.stop 47 t23696 t21799)))
(.left true 2696606445312500000000000000
(.right false 188750000000000000000000000
(.left false 968750000000000000000000000
(.left true 2590743408203125000000000000
(.right false 94375000000000000000000000
(.left false 953125000000000000000000000
(.stop 47 t23461 t22178)
(.stop 47 t23462 t22178))
(.stop 47 t23519 t22179))
(.right false 94375000000000000000000000
(.left false 953125000000000000000000000
(.stop 63 t23463 t22178)
(.left true 2643384094238281250000000000
(.stop 47 t23474 t22178)
(.stop 47 t23475 t22178)))
(.stop 47 t23697 t22179)))
(.left true 2590743408203125000000000000
(.right false 94375000000000000000000000
(.left false 984375000000000000000000000
(.stop 47 t23465 t22178)
(.stop 63 t23466 t22178))
(.stop 47 t23520 t22179))
(.left false 984375000000000000000000000
(.right false 94375000000000000000000000
(.left true 2643384094238281250000000000
(.stop 47 t23468 t22178)
(.stop 47 t23469 t22178))
(.stop 31 t23467 t22179))
(.right false 94375000000000000000000000
(.left true 2643384094238281250000000000
(.stop 47 t23470 t22178)
(.stop 47 t23471 t22178))
(.stop 47 t23521 t22179)))))
(.left false 968750000000000000000000000
(.stop 47 t23698 t21799)
(.stop 47 t23699 t21799)))
(.right false 188750000000000000000000000
(.left false 968750000000000000000000000
(.left true 2804796142578125000000000000
(.left false 953125000000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t23476 t22178)
(.stop 31 t23476 t22179))
(.right false 94375000000000000000000000
(.left true 2750410461425781250000000000
(.stop 47 t23478 t22178)
(.stop 47 t23479 t22178))
(.stop 31 t23477 t22179)))
(.left false 953125000000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t23700 t22178)
(.stop 31 t23700 t22179))
(.right false 94375000000000000000000000
(.left true 2859763488769531250000000000
(.stop 47 t23482 t22178)
(.stop 47 t23483 t22178))
(.stop 31 t23701 t22179))))
(.left true 2804796142578125000000000000
(.left false 984375000000000000000000000
(.right false 94375000000000000000000000
(.left true 2750410461425781250000000000
(.stop 47 t23486 t22178)
(.stop 47 t23487 t22178))
(.stop 31 t23522 t22179))
(.right false 94375000000000000000000000
(.left true 2750410461425781250000000000
(.stop 47 t23488 t22178)
(.stop 47 t23489 t22178))
(.stop 31 t23523 t22179)))
(.left false 984375000000000000000000000
(.right false 94375000000000000000000000
(.left true 2859763488769531250000000000
(.stop 47 t23490 t22178)
(.stop 47 t23491 t22178))
(.stop 31 t23702 t22179))
(.right false 94375000000000000000000000
(.left true 2859763488769531250000000000
(.stop 47 t23492 t22178)
(.stop 47 t23493 t22178))
(.stop 31 t23703 t22179)))))
(.left false 968750000000000000000000000
(.stop 31 t23704 t21799)
(.stop 47 t23705 t21799))))))
(.left true 2487207031250000000000000000
(.left false 937500000000000000000000000
(.right false 566250000000000000000000000
(.stop 95 t23706 t21800)
(.stop 47 t23706 t21801))
(.right false 566250000000000000000000000
(.left true 2287114257812500000000000000
(.stop 47 t23691 t21800)
(.stop 47 t23692 t21800))
(.stop 47 t23707 t21801)))
(.left false 937500000000000000000000000
(.right false 566250000000000000000000000
(.left true 2696606445312500000000000000
(.stop 31 t23695 t21800)
(.stop 31 t23696 t21800))
(.stop 47 t23708 t21801))
(.right false 566250000000000000000000000
(.left true 2696606445312500000000000000
(.stop 31 t23709 t21800)
(.stop 31 t23710 t21800))
(.stop 47 t23711 t21801)))))))
(.left true 3883203125000000000000000000
(.left false 875000000000000000000000000
(.left true 3380644531250000000000000000
(.right false 377500000000000000000000000
(.left false 812500000000000000000000000
(.left true 3143325195312500000000000000
(.right false 188750000000000000000000000
(.left false 781250000000000000000000000
(.left true 3028155517578125000000000000
(.stop 31 t23527 t21798)
(.stop 31 t23528 t21798))
(.left true 3028155517578125000000000000
(.stop 31 t23525 t21798)
(.stop 31 t23526 t21798)))
(.stop 31 t23712 t21799))
(.right false 188750000000000000000000000
(.left false 781250000000000000000000000
(.stop 31 t23529 t21798)
(.stop 31 t23530 t21798))
(.stop 23 t23713 t21799)))
(.left true 3143325195312500000000000000
(.right false 188750000000000000000000000
(.left false 843750000000000000000000000
(.left true 3028155517578125000000000000
(.stop 47 t23531 t21798)
(.stop 31 t23532 t21798))
(.left true 3028155517578125000000000000
(.stop 47 t23533 t21798)
(.stop 47 t23534 t21798)))
(.stop 31 t23714 t21799))
(.left false 843750000000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t23537 t21798)
(.stop 23 t23537 t21799))
(.right false 188750000000000000000000000
(.left true 3260821533203125000000000000
(.stop 31 t23538 t21798)
(.stop 31 t23539 t21798))
(.stop 23 t23715 t21799)))))
(.left false 812500000000000000000000000
(.left true 3143325195312500000000000000
(.stop 31 t23712 t22176)
(.stop 23 t23713 t22176))
(.left true 3143325195312500000000000000
(.stop 31 t23714 t22176)
(.stop 23 t23716 t22176))))
(.right false 377500000000000000000000000
(.left false 812500000000000000000000000
(.left true 3627270507812500000000000000
(.left false 781250000000000000000000000
(.stop 31 t23542 t21797)
(.stop 31 t23543 t21797))
(.stop 31 t23544 t21797))
(.left true 3627270507812500000000000000
(.left false 843750000000000000000000000
(.stop 47 t23545 t21797)
(.right false 188750000000000000000000000
(.stop 31 t23551 t21798)
(.stop 23 t23551 t21799)))
(.left false 843750000000000000000000000
(.stop 23 t23548 t21797)
(.stop 23 t23549 t21797))))
(.left false 812500000000000000000000000
(.stop 31 t23717 t22176)
(.left true 3627270507812500000000000000
(.stop 23 t23718 t22176)
(.stop 23 t23552 t22176)))))
(.left true 3380644531250000000000000000
(.right false 377500000000000000000000000
(.left false 937500000000000000000000000
(.left true 3143325195312500000000000000
(.left false 906250000000000000000000000
(.right false 188750000000000000000000000
(.left true 3028155517578125000000000000
(.left false 890625000000000000000000000
(.stop 47 t23553 t21798)
(.stop 47 t23554 t21798))
(.stop 47 t23555 t21798))
(.stop 31 t23719 t21799))
(.right false 188750000000000000000000000
(.left true 3028155517578125000000000000
(.left false 921875000000000000000000000
(.stop 47 t23556 t21798)
(.right false 94375000000000000000000000
(.stop 47 t23557 t22178)
(.stop 31 t23557 t22179)))
(.left false 921875000000000000000000000
(.stop 47 t23559 t21798)
(.stop 47 t23560 t21798)))
(.stop 31 t23720 t21799)))
(.left false 906250000000000000000000000
(.right false 188750000000000000000000000
(.left true 3260821533203125000000000000
(.stop 31 t23561 t21798)
(.stop 31 t23562 t21798))
(.stop 23 t23721 t21799))
(.right false 188750000000000000000000000
(.left true 3260821533203125000000000000
(.stop 47 t23563 t21798)
(.stop 31 t23564 t21798))
(.stop 23 t23722 t21799))))
(.left true 3143325195312500000000000000
(.left false 968750000000000000000000000
(.right false 188750000000000000000000000
(.left true 3028155517578125000000000000
(.left false 953125000000000000000000000
(.right false 94375000000000000000000000
(.stop 47 t23571 t22178)
(.stop 31 t23571 t22179))
(.right false 94375000000000000000000000
(.stop 47 t23572 t22178)
(.stop 31 t23572 t22179)))
(.left false 953125000000000000000000000
(.stop 47 t23569 t21798)
(.stop 47 t23570 t21798)))
(.stop 31 t23723 t21799))
(.right false 188750000000000000000000000
(.left true 3028155517578125000000000000
(.left false 984375000000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t23579 t22178)
(.stop 31 t23579 t22179))
(.right false 94375000000000000000000000
(.left true 2971443176269531250000000000
(.stop 47 t23575 t22178)
(.stop 47 t23576 t22178))
(.stop 31 t23724 t22179)))
(.left false 984375000000000000000000000
(.stop 63 t23577 t21798)
(.left true 3085449523925781250000000000
(.stop 47 t23588 t21798)
(.stop 47 t23589 t21798))))
(.stop 31 t23725 t21799)))
(.left false 968750000000000000000000000
(.right false 188750000000000000000000000
(.left true 3260821533203125000000000000
(.stop 47 t23580 t21798)
(.stop 31 t23581 t21798))
(.stop 31 t23726 t21799))
(.right false 188750000000000000000000000
(.left true 3260821533203125000000000000
(.left false 984375000000000000000000000
(.stop 47 t23582 t21798)
(.stop 47 t23583 t21798))
(.stop 47 t23584 t21798))
(.stop 31 t23727 t21799)))))
(.left false 937500000000000000000000000
(.left true 3143325195312500000000000000
(.right false 566250000000000000000000000
(.stop 31 t23728 t21800)
(.stop 23 t23728 t21801))
(.stop 31 t23729 t22176))
(.left true 3143325195312500000000000000
(.right false 566250000000000000000000000
(.stop 31 t23730 t21800)
(.stop 23 t23730 t21801))
(.stop 47 t23731 t22176))))
(.right false 377500000000000000000000000
(.left false 937500000000000000000000000
(.left true 3627270507812500000000000000
(.left false 906250000000000000000000000
(.right false 188750000000000000000000000
(.stop 31 t23598 t21798)
(.stop 23 t23598 t21799))
(.right false 188750000000000000000000000
(.stop 31 t23599 t21798)
(.stop 23 t23599 t21799)))
(.left false 906250000000000000000000000
(.stop 31 t23596 t21797)
(.stop 31 t23597 t21797)))
(.left true 3627270507812500000000000000
(.left false 968750000000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t23732 t21798)
(.stop 23 t23732 t21799))
(.right false 188750000000000000000000000
(.left true 3502794189453125000000000000
(.stop 31 t23602 t21798)
(.stop 31 t23603 t21798))
(.stop 23 t23733 t21799)))
(.left false 968750000000000000000000000
(.stop 47 t23604 t21797)
(.left true 3754073486328125000000000000
(.stop 31 t23734 t21797)
(.stop 23 t23735 t21797)))))
(.left false 937500000000000000000000000
(.left true 3627270507812500000000000000
(.stop 23 t23736 t22176)
(.stop 23 t23737 t22176))
(.left true 3627270507812500000000000000
(.stop 31 t23738 t22176)
(.stop 23 t23739 t22176))))))
(.left false 875000000000000000000000000
(.left true 4422988281250000000000000000
(.right false 377500000000000000000000000
(.left false 812500000000000000000000000
(.left true 4148442382812500000000000000
(.stop 23 t23606 t21797)
(.stop 23 t23607 t21797))
(.left true 4148442382812500000000000000
(.stop 23 t23608 t21797)
(.stop 23 t23609 t21797)))
(.left false 812500000000000000000000000
(.stop 23 t23740 t22176)
(.stop 23 t23741 t22176)))
(.left false 812500000000000000000000000
(.right false 377500000000000000000000000
(.stop 31 t23610 t21797)
(.stop 15 t23610 t22176))
(.right false 377500000000000000000000000
(.left true 4706840820312500000000000000
(.stop 23 t23613 t21797)
(.stop 15 t23614 t21797))
(.stop 15 t23742 t22176))))
(.left true 4422988281250000000000000000
(.left false 937500000000000000000000000
(.right false 377500000000000000000000000
(.left true 4148442382812500000000000000
(.stop 47 t23615 t21797)
(.stop 23 t23616 t21797))
(.stop 31 t23743 t22176))
(.right false 377500000000000000000000000
(.left true 4148442382812500000000000000
(.left false 968750000000000000000000000
(.stop 23 t23619 t21797)
(.stop 23 t23620 t21797))
(.stop 31 t23621 t21797))
(.left true 4148442382812500000000000000
(.stop 23 t23744 t22176)
(.stop 23 t23621 t22176))))
(.left false 937500000000000000000000000
(.right false 377500000000000000000000000
(.left true 4706840820312500000000000000
(.stop 23 t23624 t21797)
(.stop 15 t23625 t21797))
(.stop 23 t23745 t22176))
(.right false 377500000000000000000000000
(.left true 4706840820312500000000000000
(.stop 23 t23626 t21797)
(.stop 23 t23627 t21797))
(.stop 23 t23746 t22176))))))))))

theorem tree00_ok : Route.test 92 359 51410042138886 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R045
