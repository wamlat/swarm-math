import Subthree.CheckedTree
import Subthree.Sides.Part099
import Subthree.Sides.Part100
import Subthree.Sides.Part101
import Subthree.Sides.Part102
import Subthree.Sides.Part103
import Subthree.Sides.Part104

/-! All 1909 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R019
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b0,16,8,-9,89168623,62746847424274⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨320,92,0,90⟩
def gy : Grid := ⟨160,92,0,0⟩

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

def t07001 : Card gx false := ⟨Group099.side07001,Group099.side07001_sound⟩
def t07002 : Card gy true := ⟨Group099.side07002,Group099.side07002_sound⟩
def t07003 : Card gx false := ⟨Group099.side07003,Group099.side07003_sound⟩
def t07004 : Card gx false := ⟨Group099.side07004,Group099.side07004_sound⟩
def t07005 : Card gx false := ⟨Group099.side07005,Group099.side07005_sound⟩
def t07006 : Card gy true := ⟨Group099.side07006,Group099.side07006_sound⟩
def t07007 : Card gy true := ⟨Group099.side07007,Group099.side07007_sound⟩
def t07008 : Card gx false := ⟨Group099.side07008,Group099.side07008_sound⟩
def t07009 : Card gy true := ⟨Group099.side07009,Group099.side07009_sound⟩
def t07010 : Card gy true := ⟨Group099.side07010,Group099.side07010_sound⟩
def t07011 : Card gy true := ⟨Group099.side07011,Group099.side07011_sound⟩
def t07012 : Card gx false := ⟨Group099.side07012,Group099.side07012_sound⟩
def t07013 : Card gx false := ⟨Group099.side07013,Group099.side07013_sound⟩
def t07014 : Card gx false := ⟨Group099.side07014,Group099.side07014_sound⟩
def t07015 : Card gx false := ⟨Group099.side07015,Group099.side07015_sound⟩
def t07016 : Card gx false := ⟨Group099.side07016,Group099.side07016_sound⟩
def t07017 : Card gx false := ⟨Group099.side07017,Group099.side07017_sound⟩
def t07018 : Card gx false := ⟨Group099.side07018,Group099.side07018_sound⟩
def t07019 : Card gy true := ⟨Group099.side07019,Group099.side07019_sound⟩
def t07020 : Card gy true := ⟨Group099.side07020,Group099.side07020_sound⟩
def t07021 : Card gx false := ⟨Group099.side07021,Group099.side07021_sound⟩
def t07022 : Card gx false := ⟨Group099.side07022,Group099.side07022_sound⟩
def t07023 : Card gy true := ⟨Group099.side07023,Group099.side07023_sound⟩
def t07024 : Card gy true := ⟨Group099.side07024,Group099.side07024_sound⟩
def t07025 : Card gy true := ⟨Group099.side07025,Group099.side07025_sound⟩
def t07026 : Card gy true := ⟨Group099.side07026,Group099.side07026_sound⟩
def t07027 : Card gy true := ⟨Group099.side07027,Group099.side07027_sound⟩
def t07028 : Card gy true := ⟨Group099.side07028,Group099.side07028_sound⟩
def t07029 : Card gy true := ⟨Group099.side07029,Group099.side07029_sound⟩
def t07030 : Card gy true := ⟨Group099.side07030,Group099.side07030_sound⟩
def t07031 : Card gy true := ⟨Group099.side07031,Group099.side07031_sound⟩
def t07032 : Card gy true := ⟨Group099.side07032,Group099.side07032_sound⟩
def t07033 : Card gx false := ⟨Group099.side07033,Group099.side07033_sound⟩
def t07034 : Card gy true := ⟨Group099.side07034,Group099.side07034_sound⟩
def t07035 : Card gx false := ⟨Group099.side07035,Group099.side07035_sound⟩
def t07036 : Card gy true := ⟨Group099.side07036,Group099.side07036_sound⟩
def t07037 : Card gx false := ⟨Group099.side07037,Group099.side07037_sound⟩
def t07038 : Card gx false := ⟨Group099.side07038,Group099.side07038_sound⟩
def t07039 : Card gy true := ⟨Group099.side07039,Group099.side07039_sound⟩
def t07040 : Card gx false := ⟨Group099.side07040,Group099.side07040_sound⟩
def t07041 : Card gx false := ⟨Group099.side07041,Group099.side07041_sound⟩
def t07042 : Card gy true := ⟨Group099.side07042,Group099.side07042_sound⟩
def t07043 : Card gy true := ⟨Group099.side07043,Group099.side07043_sound⟩
def t07044 : Card gx false := ⟨Group099.side07044,Group099.side07044_sound⟩
def t07045 : Card gx false := ⟨Group099.side07045,Group099.side07045_sound⟩
def t07046 : Card gx false := ⟨Group099.side07046,Group099.side07046_sound⟩
def t07047 : Card gx false := ⟨Group099.side07047,Group099.side07047_sound⟩
def t07048 : Card gx false := ⟨Group099.side07048,Group099.side07048_sound⟩
def t07049 : Card gx false := ⟨Group099.side07049,Group099.side07049_sound⟩
def t07050 : Card gx false := ⟨Group099.side07050,Group099.side07050_sound⟩
def t07051 : Card gx false := ⟨Group099.side07051,Group099.side07051_sound⟩
def t07052 : Card gx false := ⟨Group099.side07052,Group099.side07052_sound⟩
def t07053 : Card gx false := ⟨Group099.side07053,Group099.side07053_sound⟩
def t07054 : Card gx false := ⟨Group099.side07054,Group099.side07054_sound⟩
def t07055 : Card gx false := ⟨Group099.side07055,Group099.side07055_sound⟩
def t07056 : Card gx false := ⟨Group099.side07056,Group099.side07056_sound⟩
def t07057 : Card gx false := ⟨Group099.side07057,Group099.side07057_sound⟩
def t07058 : Card gy true := ⟨Group099.side07058,Group099.side07058_sound⟩
def t07059 : Card gx false := ⟨Group099.side07059,Group099.side07059_sound⟩
def t07060 : Card gx false := ⟨Group099.side07060,Group099.side07060_sound⟩
def t07061 : Card gx false := ⟨Group099.side07061,Group099.side07061_sound⟩
def t07062 : Card gx false := ⟨Group099.side07062,Group099.side07062_sound⟩
def t07063 : Card gx false := ⟨Group099.side07063,Group099.side07063_sound⟩
def t07064 : Card gx false := ⟨Group099.side07064,Group099.side07064_sound⟩
def t07065 : Card gx false := ⟨Group099.side07065,Group099.side07065_sound⟩
def t07066 : Card gx false := ⟨Group099.side07066,Group099.side07066_sound⟩
def t07067 : Card gx false := ⟨Group099.side07067,Group099.side07067_sound⟩
def t07068 : Card gx false := ⟨Group099.side07068,Group099.side07068_sound⟩
def t07069 : Card gx false := ⟨Group099.side07069,Group099.side07069_sound⟩
def t07070 : Card gx false := ⟨Group099.side07070,Group099.side07070_sound⟩
def t07071 : Card gx false := ⟨Group099.side07071,Group099.side07071_sound⟩
def t07072 : Card gx false := ⟨Group099.side07072,Group099.side07072_sound⟩
def t07073 : Card gx false := ⟨Group099.side07073,Group099.side07073_sound⟩
def t07074 : Card gx false := ⟨Group099.side07074,Group099.side07074_sound⟩
def t07075 : Card gx false := ⟨Group099.side07075,Group099.side07075_sound⟩
def t07076 : Card gx false := ⟨Group099.side07076,Group099.side07076_sound⟩
def t07077 : Card gx false := ⟨Group099.side07077,Group099.side07077_sound⟩
def t07078 : Card gx false := ⟨Group099.side07078,Group099.side07078_sound⟩
def t07079 : Card gx false := ⟨Group099.side07079,Group099.side07079_sound⟩
def t07080 : Card gx false := ⟨Group099.side07080,Group099.side07080_sound⟩
def t07081 : Card gx false := ⟨Group099.side07081,Group099.side07081_sound⟩
def t07082 : Card gy true := ⟨Group099.side07082,Group099.side07082_sound⟩
def t07083 : Card gy true := ⟨Group099.side07083,Group099.side07083_sound⟩
def t07084 : Card gy true := ⟨Group100.side07084,Group100.side07084_sound⟩
def t07085 : Card gy true := ⟨Group100.side07085,Group100.side07085_sound⟩
def t07086 : Card gx false := ⟨Group100.side07086,Group100.side07086_sound⟩
def t07087 : Card gx false := ⟨Group100.side07087,Group100.side07087_sound⟩
def t07088 : Card gx false := ⟨Group100.side07088,Group100.side07088_sound⟩
def t07089 : Card gx false := ⟨Group100.side07089,Group100.side07089_sound⟩
def t07090 : Card gx false := ⟨Group100.side07090,Group100.side07090_sound⟩
def t07091 : Card gx false := ⟨Group100.side07091,Group100.side07091_sound⟩
def t07092 : Card gx false := ⟨Group100.side07092,Group100.side07092_sound⟩
def t07093 : Card gx false := ⟨Group100.side07093,Group100.side07093_sound⟩
def t07094 : Card gx false := ⟨Group100.side07094,Group100.side07094_sound⟩
def t07095 : Card gx false := ⟨Group100.side07095,Group100.side07095_sound⟩
def t07096 : Card gx false := ⟨Group100.side07096,Group100.side07096_sound⟩
def t07097 : Card gx false := ⟨Group100.side07097,Group100.side07097_sound⟩
def t07098 : Card gx false := ⟨Group100.side07098,Group100.side07098_sound⟩
def t07099 : Card gx false := ⟨Group100.side07099,Group100.side07099_sound⟩
def t07100 : Card gx false := ⟨Group100.side07100,Group100.side07100_sound⟩
def t07101 : Card gx false := ⟨Group100.side07101,Group100.side07101_sound⟩
def t07102 : Card gx false := ⟨Group100.side07102,Group100.side07102_sound⟩
def t07103 : Card gx false := ⟨Group100.side07103,Group100.side07103_sound⟩
def t07104 : Card gx false := ⟨Group100.side07104,Group100.side07104_sound⟩
def t07105 : Card gx false := ⟨Group100.side07105,Group100.side07105_sound⟩
def t07106 : Card gx false := ⟨Group100.side07106,Group100.side07106_sound⟩
def t07107 : Card gx false := ⟨Group100.side07107,Group100.side07107_sound⟩
def t07108 : Card gx false := ⟨Group100.side07108,Group100.side07108_sound⟩
def t07109 : Card gx false := ⟨Group100.side07109,Group100.side07109_sound⟩
def t07110 : Card gx false := ⟨Group100.side07110,Group100.side07110_sound⟩
def t07111 : Card gx false := ⟨Group100.side07111,Group100.side07111_sound⟩
def t07112 : Card gx false := ⟨Group100.side07112,Group100.side07112_sound⟩
def t07113 : Card gx false := ⟨Group100.side07113,Group100.side07113_sound⟩
def t07114 : Card gx false := ⟨Group100.side07114,Group100.side07114_sound⟩
def t07115 : Card gx false := ⟨Group100.side07115,Group100.side07115_sound⟩
def t07116 : Card gx false := ⟨Group100.side07116,Group100.side07116_sound⟩
def t07117 : Card gx false := ⟨Group100.side07117,Group100.side07117_sound⟩
def t07118 : Card gx false := ⟨Group100.side07118,Group100.side07118_sound⟩
def t07119 : Card gx false := ⟨Group100.side07119,Group100.side07119_sound⟩
def t07120 : Card gx false := ⟨Group100.side07120,Group100.side07120_sound⟩
def t07121 : Card gx false := ⟨Group100.side07121,Group100.side07121_sound⟩
def t07122 : Card gx false := ⟨Group100.side07122,Group100.side07122_sound⟩
def t07123 : Card gx false := ⟨Group100.side07123,Group100.side07123_sound⟩
def t07124 : Card gx false := ⟨Group100.side07124,Group100.side07124_sound⟩
def t07125 : Card gx false := ⟨Group100.side07125,Group100.side07125_sound⟩
def t07126 : Card gx false := ⟨Group100.side07126,Group100.side07126_sound⟩
def t07127 : Card gx false := ⟨Group100.side07127,Group100.side07127_sound⟩
def t07128 : Card gx false := ⟨Group100.side07128,Group100.side07128_sound⟩
def t07129 : Card gx false := ⟨Group100.side07129,Group100.side07129_sound⟩
def t07130 : Card gx false := ⟨Group100.side07130,Group100.side07130_sound⟩
def t07131 : Card gx false := ⟨Group100.side07131,Group100.side07131_sound⟩
def t07132 : Card gx false := ⟨Group100.side07132,Group100.side07132_sound⟩
def t07133 : Card gx false := ⟨Group100.side07133,Group100.side07133_sound⟩
def t07134 : Card gx false := ⟨Group100.side07134,Group100.side07134_sound⟩
def t07135 : Card gx false := ⟨Group100.side07135,Group100.side07135_sound⟩
def t07136 : Card gx false := ⟨Group100.side07136,Group100.side07136_sound⟩
def t07137 : Card gx false := ⟨Group100.side07137,Group100.side07137_sound⟩
def t07138 : Card gx false := ⟨Group100.side07138,Group100.side07138_sound⟩
def t07139 : Card gx false := ⟨Group100.side07139,Group100.side07139_sound⟩
def t07140 : Card gx false := ⟨Group100.side07140,Group100.side07140_sound⟩
def t07141 : Card gx false := ⟨Group100.side07141,Group100.side07141_sound⟩
def t07142 : Card gx false := ⟨Group100.side07142,Group100.side07142_sound⟩
def t07143 : Card gx false := ⟨Group100.side07143,Group100.side07143_sound⟩
def t07144 : Card gx false := ⟨Group100.side07144,Group100.side07144_sound⟩
def t07145 : Card gx false := ⟨Group100.side07145,Group100.side07145_sound⟩
def t07146 : Card gx false := ⟨Group100.side07146,Group100.side07146_sound⟩
def t07147 : Card gx false := ⟨Group100.side07147,Group100.side07147_sound⟩
def t07148 : Card gx false := ⟨Group100.side07148,Group100.side07148_sound⟩
def t07149 : Card gx false := ⟨Group100.side07149,Group100.side07149_sound⟩
def t07150 : Card gx false := ⟨Group100.side07150,Group100.side07150_sound⟩
def t07151 : Card gx false := ⟨Group100.side07151,Group100.side07151_sound⟩
def t07152 : Card gx false := ⟨Group100.side07152,Group100.side07152_sound⟩
def t07153 : Card gx false := ⟨Group100.side07153,Group100.side07153_sound⟩
def t07154 : Card gx false := ⟨Group100.side07154,Group100.side07154_sound⟩
def t07155 : Card gx false := ⟨Group100.side07155,Group100.side07155_sound⟩
def t07156 : Card gx false := ⟨Group100.side07156,Group100.side07156_sound⟩
def t07157 : Card gy true := ⟨Group100.side07157,Group100.side07157_sound⟩
def t07158 : Card gx false := ⟨Group100.side07158,Group100.side07158_sound⟩
def t07159 : Card gx false := ⟨Group100.side07159,Group100.side07159_sound⟩
def t07160 : Card gx false := ⟨Group100.side07160,Group100.side07160_sound⟩
def t07161 : Card gx false := ⟨Group100.side07161,Group100.side07161_sound⟩
def t07162 : Card gx false := ⟨Group100.side07162,Group100.side07162_sound⟩
def t07163 : Card gx false := ⟨Group100.side07163,Group100.side07163_sound⟩
def t07164 : Card gx false := ⟨Group100.side07164,Group100.side07164_sound⟩
def t07165 : Card gx false := ⟨Group100.side07165,Group100.side07165_sound⟩
def t07166 : Card gx false := ⟨Group100.side07166,Group100.side07166_sound⟩
def t07167 : Card gx false := ⟨Group100.side07167,Group100.side07167_sound⟩
def t07168 : Card gx false := ⟨Group100.side07168,Group100.side07168_sound⟩
def t07169 : Card gx false := ⟨Group100.side07169,Group100.side07169_sound⟩
def t07170 : Card gx false := ⟨Group100.side07170,Group100.side07170_sound⟩
def t07171 : Card gx false := ⟨Group100.side07171,Group100.side07171_sound⟩
def t07172 : Card gx false := ⟨Group100.side07172,Group100.side07172_sound⟩
def t07173 : Card gx false := ⟨Group100.side07173,Group100.side07173_sound⟩
def t07174 : Card gx false := ⟨Group100.side07174,Group100.side07174_sound⟩
def t07175 : Card gx false := ⟨Group100.side07175,Group100.side07175_sound⟩
def t07176 : Card gx false := ⟨Group100.side07176,Group100.side07176_sound⟩
def t07177 : Card gx false := ⟨Group100.side07177,Group100.side07177_sound⟩
def t07178 : Card gx false := ⟨Group100.side07178,Group100.side07178_sound⟩
def t07179 : Card gx false := ⟨Group100.side07179,Group100.side07179_sound⟩
def t07180 : Card gx false := ⟨Group100.side07180,Group100.side07180_sound⟩
def t07181 : Card gx false := ⟨Group100.side07181,Group100.side07181_sound⟩
def t07182 : Card gx false := ⟨Group100.side07182,Group100.side07182_sound⟩
def t07183 : Card gx false := ⟨Group100.side07183,Group100.side07183_sound⟩
def t07184 : Card gx false := ⟨Group101.side07184,Group101.side07184_sound⟩
def t07185 : Card gx false := ⟨Group101.side07185,Group101.side07185_sound⟩
def t07186 : Card gx false := ⟨Group101.side07186,Group101.side07186_sound⟩
def t07187 : Card gx false := ⟨Group101.side07187,Group101.side07187_sound⟩
def t07188 : Card gx false := ⟨Group101.side07188,Group101.side07188_sound⟩
def t07189 : Card gx false := ⟨Group101.side07189,Group101.side07189_sound⟩
def t07190 : Card gx false := ⟨Group101.side07190,Group101.side07190_sound⟩
def t07191 : Card gx false := ⟨Group101.side07191,Group101.side07191_sound⟩
def t07192 : Card gx false := ⟨Group101.side07192,Group101.side07192_sound⟩
def t07193 : Card gx false := ⟨Group101.side07193,Group101.side07193_sound⟩
def t07194 : Card gx false := ⟨Group101.side07194,Group101.side07194_sound⟩
def t07195 : Card gx false := ⟨Group101.side07195,Group101.side07195_sound⟩
def t07196 : Card gx false := ⟨Group101.side07196,Group101.side07196_sound⟩
def t07197 : Card gx false := ⟨Group101.side07197,Group101.side07197_sound⟩
def t07198 : Card gx false := ⟨Group101.side07198,Group101.side07198_sound⟩
def t07199 : Card gx false := ⟨Group101.side07199,Group101.side07199_sound⟩
def t07200 : Card gx false := ⟨Group101.side07200,Group101.side07200_sound⟩
def t07201 : Card gx false := ⟨Group101.side07201,Group101.side07201_sound⟩
def t07202 : Card gx false := ⟨Group101.side07202,Group101.side07202_sound⟩
def t07203 : Card gx false := ⟨Group101.side07203,Group101.side07203_sound⟩
def t07204 : Card gx false := ⟨Group101.side07204,Group101.side07204_sound⟩
def t07205 : Card gx false := ⟨Group101.side07205,Group101.side07205_sound⟩
def t07206 : Card gx false := ⟨Group101.side07206,Group101.side07206_sound⟩
def t07207 : Card gx false := ⟨Group101.side07207,Group101.side07207_sound⟩
def t07208 : Card gx false := ⟨Group101.side07208,Group101.side07208_sound⟩
def t07209 : Card gx false := ⟨Group101.side07209,Group101.side07209_sound⟩
def t07210 : Card gx false := ⟨Group101.side07210,Group101.side07210_sound⟩
def t07211 : Card gx false := ⟨Group101.side07211,Group101.side07211_sound⟩
def t07212 : Card gx false := ⟨Group101.side07212,Group101.side07212_sound⟩
def t07213 : Card gx false := ⟨Group101.side07213,Group101.side07213_sound⟩
def t07214 : Card gx false := ⟨Group101.side07214,Group101.side07214_sound⟩
def t07215 : Card gx false := ⟨Group101.side07215,Group101.side07215_sound⟩
def t07216 : Card gx false := ⟨Group101.side07216,Group101.side07216_sound⟩
def t07217 : Card gx false := ⟨Group101.side07217,Group101.side07217_sound⟩
def t07218 : Card gx false := ⟨Group101.side07218,Group101.side07218_sound⟩
def t07219 : Card gx false := ⟨Group101.side07219,Group101.side07219_sound⟩
def t07220 : Card gx false := ⟨Group101.side07220,Group101.side07220_sound⟩
def t07221 : Card gx false := ⟨Group101.side07221,Group101.side07221_sound⟩
def t07222 : Card gx false := ⟨Group101.side07222,Group101.side07222_sound⟩
def t07223 : Card gx false := ⟨Group101.side07223,Group101.side07223_sound⟩
def t07224 : Card gx false := ⟨Group101.side07224,Group101.side07224_sound⟩
def t07225 : Card gx false := ⟨Group101.side07225,Group101.side07225_sound⟩
def t07226 : Card gx false := ⟨Group101.side07226,Group101.side07226_sound⟩
def t07227 : Card gx false := ⟨Group101.side07227,Group101.side07227_sound⟩
def t07228 : Card gx false := ⟨Group101.side07228,Group101.side07228_sound⟩
def t07229 : Card gx false := ⟨Group101.side07229,Group101.side07229_sound⟩
def t07230 : Card gx false := ⟨Group101.side07230,Group101.side07230_sound⟩
def t07231 : Card gx false := ⟨Group101.side07231,Group101.side07231_sound⟩
def t07232 : Card gx false := ⟨Group101.side07232,Group101.side07232_sound⟩
def t07233 : Card gx false := ⟨Group101.side07233,Group101.side07233_sound⟩
def t07234 : Card gx false := ⟨Group101.side07234,Group101.side07234_sound⟩
def t07235 : Card gx false := ⟨Group101.side07235,Group101.side07235_sound⟩
def t07236 : Card gx false := ⟨Group101.side07236,Group101.side07236_sound⟩
def t07237 : Card gx false := ⟨Group101.side07237,Group101.side07237_sound⟩
def t07238 : Card gx false := ⟨Group101.side07238,Group101.side07238_sound⟩
def t07239 : Card gx false := ⟨Group101.side07239,Group101.side07239_sound⟩
def t07240 : Card gx false := ⟨Group101.side07240,Group101.side07240_sound⟩
def t07241 : Card gx false := ⟨Group101.side07241,Group101.side07241_sound⟩
def t07242 : Card gx false := ⟨Group101.side07242,Group101.side07242_sound⟩
def t07243 : Card gx false := ⟨Group101.side07243,Group101.side07243_sound⟩
def t07244 : Card gx false := ⟨Group101.side07244,Group101.side07244_sound⟩
def t07245 : Card gx false := ⟨Group101.side07245,Group101.side07245_sound⟩
def t07246 : Card gx false := ⟨Group101.side07246,Group101.side07246_sound⟩
def t07247 : Card gx false := ⟨Group101.side07247,Group101.side07247_sound⟩
def t07248 : Card gx false := ⟨Group101.side07248,Group101.side07248_sound⟩
def t07249 : Card gx false := ⟨Group101.side07249,Group101.side07249_sound⟩
def t07250 : Card gx false := ⟨Group101.side07250,Group101.side07250_sound⟩
def t07251 : Card gx false := ⟨Group101.side07251,Group101.side07251_sound⟩
def t07252 : Card gx false := ⟨Group101.side07252,Group101.side07252_sound⟩
def t07253 : Card gx false := ⟨Group101.side07253,Group101.side07253_sound⟩
def t07254 : Card gx false := ⟨Group101.side07254,Group101.side07254_sound⟩
def t07255 : Card gx false := ⟨Group101.side07255,Group101.side07255_sound⟩
def t07256 : Card gx false := ⟨Group101.side07256,Group101.side07256_sound⟩
def t07257 : Card gx false := ⟨Group101.side07257,Group101.side07257_sound⟩
def t07258 : Card gx false := ⟨Group101.side07258,Group101.side07258_sound⟩
def t07259 : Card gx false := ⟨Group101.side07259,Group101.side07259_sound⟩
def t07260 : Card gx false := ⟨Group101.side07260,Group101.side07260_sound⟩
def t07261 : Card gx false := ⟨Group101.side07261,Group101.side07261_sound⟩
def t07262 : Card gx false := ⟨Group101.side07262,Group101.side07262_sound⟩
def t07263 : Card gx false := ⟨Group101.side07263,Group101.side07263_sound⟩
def t07264 : Card gx false := ⟨Group101.side07264,Group101.side07264_sound⟩
def t07265 : Card gx false := ⟨Group101.side07265,Group101.side07265_sound⟩
def t07266 : Card gx false := ⟨Group101.side07266,Group101.side07266_sound⟩
def t07267 : Card gx false := ⟨Group101.side07267,Group101.side07267_sound⟩
def t07268 : Card gx false := ⟨Group101.side07268,Group101.side07268_sound⟩
def t07269 : Card gx false := ⟨Group101.side07269,Group101.side07269_sound⟩
def t07270 : Card gx false := ⟨Group101.side07270,Group101.side07270_sound⟩
def t07271 : Card gx false := ⟨Group101.side07271,Group101.side07271_sound⟩
def t07272 : Card gx false := ⟨Group102.side07272,Group102.side07272_sound⟩
def t07273 : Card gx false := ⟨Group102.side07273,Group102.side07273_sound⟩
def t07274 : Card gx false := ⟨Group102.side07274,Group102.side07274_sound⟩
def t07275 : Card gx false := ⟨Group102.side07275,Group102.side07275_sound⟩
def t07276 : Card gx false := ⟨Group102.side07276,Group102.side07276_sound⟩
def t07277 : Card gx false := ⟨Group102.side07277,Group102.side07277_sound⟩
def t07278 : Card gx false := ⟨Group102.side07278,Group102.side07278_sound⟩
def t07279 : Card gx false := ⟨Group102.side07279,Group102.side07279_sound⟩
def t07280 : Card gx false := ⟨Group102.side07280,Group102.side07280_sound⟩
def t07281 : Card gx false := ⟨Group102.side07281,Group102.side07281_sound⟩
def t07282 : Card gx false := ⟨Group102.side07282,Group102.side07282_sound⟩
def t07283 : Card gx false := ⟨Group102.side07283,Group102.side07283_sound⟩
def t07284 : Card gx false := ⟨Group102.side07284,Group102.side07284_sound⟩
def t07285 : Card gx false := ⟨Group102.side07285,Group102.side07285_sound⟩
def t07286 : Card gx false := ⟨Group102.side07286,Group102.side07286_sound⟩
def t07287 : Card gx false := ⟨Group102.side07287,Group102.side07287_sound⟩
def t07288 : Card gx false := ⟨Group102.side07288,Group102.side07288_sound⟩
def t07289 : Card gx false := ⟨Group102.side07289,Group102.side07289_sound⟩
def t07290 : Card gx false := ⟨Group102.side07290,Group102.side07290_sound⟩
def t07291 : Card gx false := ⟨Group102.side07291,Group102.side07291_sound⟩
def t07292 : Card gx false := ⟨Group102.side07292,Group102.side07292_sound⟩
def t07293 : Card gx false := ⟨Group102.side07293,Group102.side07293_sound⟩
def t07294 : Card gx false := ⟨Group102.side07294,Group102.side07294_sound⟩
def t07295 : Card gx false := ⟨Group102.side07295,Group102.side07295_sound⟩
def t07296 : Card gx false := ⟨Group102.side07296,Group102.side07296_sound⟩
def t07297 : Card gx false := ⟨Group102.side07297,Group102.side07297_sound⟩
def t07298 : Card gx false := ⟨Group102.side07298,Group102.side07298_sound⟩
def t07299 : Card gx false := ⟨Group102.side07299,Group102.side07299_sound⟩
def t07300 : Card gx false := ⟨Group102.side07300,Group102.side07300_sound⟩
def t07301 : Card gx false := ⟨Group102.side07301,Group102.side07301_sound⟩
def t07302 : Card gx false := ⟨Group102.side07302,Group102.side07302_sound⟩
def t07303 : Card gx false := ⟨Group102.side07303,Group102.side07303_sound⟩
def t07304 : Card gx false := ⟨Group102.side07304,Group102.side07304_sound⟩
def t07305 : Card gx false := ⟨Group102.side07305,Group102.side07305_sound⟩
def t07306 : Card gx false := ⟨Group102.side07306,Group102.side07306_sound⟩
def t07307 : Card gx false := ⟨Group102.side07307,Group102.side07307_sound⟩
def t07308 : Card gx false := ⟨Group102.side07308,Group102.side07308_sound⟩
def t07309 : Card gx false := ⟨Group102.side07309,Group102.side07309_sound⟩
def t07310 : Card gx false := ⟨Group102.side07310,Group102.side07310_sound⟩
def t07311 : Card gx false := ⟨Group102.side07311,Group102.side07311_sound⟩
def t07312 : Card gx false := ⟨Group102.side07312,Group102.side07312_sound⟩
def t07313 : Card gx false := ⟨Group102.side07313,Group102.side07313_sound⟩
def t07314 : Card gx false := ⟨Group102.side07314,Group102.side07314_sound⟩
def t07315 : Card gx false := ⟨Group102.side07315,Group102.side07315_sound⟩
def t07316 : Card gx false := ⟨Group102.side07316,Group102.side07316_sound⟩
def t07317 : Card gx false := ⟨Group102.side07317,Group102.side07317_sound⟩
def t07318 : Card gx false := ⟨Group102.side07318,Group102.side07318_sound⟩
def t07319 : Card gx false := ⟨Group102.side07319,Group102.side07319_sound⟩
def t07320 : Card gx false := ⟨Group102.side07320,Group102.side07320_sound⟩
def t07321 : Card gx false := ⟨Group102.side07321,Group102.side07321_sound⟩
def t07322 : Card gx false := ⟨Group102.side07322,Group102.side07322_sound⟩
def t07323 : Card gx false := ⟨Group102.side07323,Group102.side07323_sound⟩
def t07324 : Card gx false := ⟨Group102.side07324,Group102.side07324_sound⟩
def t07325 : Card gx false := ⟨Group102.side07325,Group102.side07325_sound⟩
def t07326 : Card gx false := ⟨Group102.side07326,Group102.side07326_sound⟩
def t07327 : Card gx false := ⟨Group102.side07327,Group102.side07327_sound⟩
def t07328 : Card gx false := ⟨Group102.side07328,Group102.side07328_sound⟩
def t07329 : Card gx false := ⟨Group102.side07329,Group102.side07329_sound⟩
def t07330 : Card gx false := ⟨Group102.side07330,Group102.side07330_sound⟩
def t07331 : Card gx false := ⟨Group103.side07331,Group103.side07331_sound⟩
def t07332 : Card gx false := ⟨Group103.side07332,Group103.side07332_sound⟩
def t07333 : Card gx false := ⟨Group103.side07333,Group103.side07333_sound⟩
def t07334 : Card gx false := ⟨Group103.side07334,Group103.side07334_sound⟩
def t07335 : Card gx false := ⟨Group103.side07335,Group103.side07335_sound⟩
def t07336 : Card gx false := ⟨Group103.side07336,Group103.side07336_sound⟩
def t07337 : Card gx false := ⟨Group103.side07337,Group103.side07337_sound⟩
def t07338 : Card gx false := ⟨Group103.side07338,Group103.side07338_sound⟩
def t07339 : Card gx false := ⟨Group103.side07339,Group103.side07339_sound⟩
def t07340 : Card gx false := ⟨Group103.side07340,Group103.side07340_sound⟩
def t07341 : Card gx false := ⟨Group103.side07341,Group103.side07341_sound⟩
def t07342 : Card gx false := ⟨Group103.side07342,Group103.side07342_sound⟩
def t07343 : Card gx false := ⟨Group103.side07343,Group103.side07343_sound⟩
def t07344 : Card gx false := ⟨Group103.side07344,Group103.side07344_sound⟩
def t07345 : Card gx false := ⟨Group103.side07345,Group103.side07345_sound⟩
def t07346 : Card gx false := ⟨Group103.side07346,Group103.side07346_sound⟩
def t07347 : Card gx false := ⟨Group103.side07347,Group103.side07347_sound⟩
def t07348 : Card gx false := ⟨Group103.side07348,Group103.side07348_sound⟩
def t07349 : Card gx false := ⟨Group103.side07349,Group103.side07349_sound⟩
def t07350 : Card gx false := ⟨Group103.side07350,Group103.side07350_sound⟩
def t07351 : Card gx false := ⟨Group103.side07351,Group103.side07351_sound⟩
def t07352 : Card gx false := ⟨Group103.side07352,Group103.side07352_sound⟩
def t07353 : Card gx false := ⟨Group103.side07353,Group103.side07353_sound⟩
def t07354 : Card gx false := ⟨Group103.side07354,Group103.side07354_sound⟩
def t07355 : Card gx false := ⟨Group103.side07355,Group103.side07355_sound⟩
def t07356 : Card gx false := ⟨Group103.side07356,Group103.side07356_sound⟩
def t07357 : Card gx false := ⟨Group103.side07357,Group103.side07357_sound⟩
def t07358 : Card gx false := ⟨Group103.side07358,Group103.side07358_sound⟩
def t07359 : Card gx false := ⟨Group103.side07359,Group103.side07359_sound⟩
def t07360 : Card gx false := ⟨Group103.side07360,Group103.side07360_sound⟩
def t07361 : Card gx false := ⟨Group103.side07361,Group103.side07361_sound⟩
def t07362 : Card gx false := ⟨Group103.side07362,Group103.side07362_sound⟩
def t07363 : Card gx false := ⟨Group103.side07363,Group103.side07363_sound⟩
def t07364 : Card gx false := ⟨Group103.side07364,Group103.side07364_sound⟩
def t07365 : Card gx false := ⟨Group103.side07365,Group103.side07365_sound⟩
def t07366 : Card gx false := ⟨Group103.side07366,Group103.side07366_sound⟩
def t07367 : Card gx false := ⟨Group103.side07367,Group103.side07367_sound⟩
def t07368 : Card gx false := ⟨Group103.side07368,Group103.side07368_sound⟩
def t07369 : Card gx false := ⟨Group103.side07369,Group103.side07369_sound⟩
def t07370 : Card gx false := ⟨Group103.side07370,Group103.side07370_sound⟩
def t07371 : Card gx false := ⟨Group103.side07371,Group103.side07371_sound⟩
def t07372 : Card gx false := ⟨Group103.side07372,Group103.side07372_sound⟩
def t07373 : Card gx false := ⟨Group103.side07373,Group103.side07373_sound⟩
def t07374 : Card gx false := ⟨Group103.side07374,Group103.side07374_sound⟩
def t07375 : Card gx false := ⟨Group103.side07375,Group103.side07375_sound⟩
def t07376 : Card gx false := ⟨Group103.side07376,Group103.side07376_sound⟩
def t07377 : Card gx false := ⟨Group103.side07377,Group103.side07377_sound⟩
def t07378 : Card gx false := ⟨Group103.side07378,Group103.side07378_sound⟩
def t07379 : Card gx false := ⟨Group103.side07379,Group103.side07379_sound⟩
def t07380 : Card gx false := ⟨Group103.side07380,Group103.side07380_sound⟩
def t07381 : Card gx false := ⟨Group103.side07381,Group103.side07381_sound⟩
def t07382 : Card gx false := ⟨Group103.side07382,Group103.side07382_sound⟩
def t07383 : Card gx false := ⟨Group103.side07383,Group103.side07383_sound⟩
def t07384 : Card gx false := ⟨Group103.side07384,Group103.side07384_sound⟩
def t07385 : Card gx false := ⟨Group103.side07385,Group103.side07385_sound⟩
def t07386 : Card gx false := ⟨Group103.side07386,Group103.side07386_sound⟩
def t07387 : Card gx false := ⟨Group103.side07387,Group103.side07387_sound⟩
def t07388 : Card gx false := ⟨Group103.side07388,Group103.side07388_sound⟩
def t07389 : Card gx false := ⟨Group103.side07389,Group103.side07389_sound⟩
def t07390 : Card gx false := ⟨Group103.side07390,Group103.side07390_sound⟩
def t07391 : Card gx false := ⟨Group103.side07391,Group103.side07391_sound⟩
def t07392 : Card gx false := ⟨Group103.side07392,Group103.side07392_sound⟩
def t07393 : Card gx false := ⟨Group103.side07393,Group103.side07393_sound⟩
def t07394 : Card gx false := ⟨Group103.side07394,Group103.side07394_sound⟩
def t07395 : Card gx false := ⟨Group103.side07395,Group103.side07395_sound⟩
def t07396 : Card gx false := ⟨Group103.side07396,Group103.side07396_sound⟩
def t07397 : Card gx false := ⟨Group103.side07397,Group103.side07397_sound⟩
def t07398 : Card gx false := ⟨Group103.side07398,Group103.side07398_sound⟩
def t07399 : Card gx false := ⟨Group103.side07399,Group103.side07399_sound⟩
def t07400 : Card gx false := ⟨Group103.side07400,Group103.side07400_sound⟩
def t07401 : Card gx false := ⟨Group103.side07401,Group103.side07401_sound⟩
def t07402 : Card gx false := ⟨Group103.side07402,Group103.side07402_sound⟩
def t07403 : Card gx false := ⟨Group103.side07403,Group103.side07403_sound⟩
def t07404 : Card gy true := ⟨Group103.side07404,Group103.side07404_sound⟩
def t07405 : Card gy true := ⟨Group103.side07405,Group103.side07405_sound⟩
def t07406 : Card gx false := ⟨Group103.side07406,Group103.side07406_sound⟩
def t07407 : Card gx false := ⟨Group103.side07407,Group103.side07407_sound⟩
def t07408 : Card gx false := ⟨Group103.side07408,Group103.side07408_sound⟩
def t07409 : Card gx false := ⟨Group103.side07409,Group103.side07409_sound⟩
def t07410 : Card gx false := ⟨Group103.side07410,Group103.side07410_sound⟩
def t07411 : Card gx false := ⟨Group103.side07411,Group103.side07411_sound⟩
def t07412 : Card gy true := ⟨Group103.side07412,Group103.side07412_sound⟩
def t07413 : Card gy true := ⟨Group103.side07413,Group103.side07413_sound⟩
def t07414 : Card gx false := ⟨Group103.side07414,Group103.side07414_sound⟩
def t07415 : Card gx false := ⟨Group103.side07415,Group103.side07415_sound⟩
def t07416 : Card gx false := ⟨Group103.side07416,Group103.side07416_sound⟩
def t07417 : Card gx false := ⟨Group104.side07417,Group104.side07417_sound⟩
def t07418 : Card gx false := ⟨Group104.side07418,Group104.side07418_sound⟩
def t07419 : Card gx false := ⟨Group104.side07419,Group104.side07419_sound⟩
def t07420 : Card gx false := ⟨Group104.side07420,Group104.side07420_sound⟩
def t07421 : Card gx false := ⟨Group104.side07421,Group104.side07421_sound⟩
def t07422 : Card gx false := ⟨Group104.side07422,Group104.side07422_sound⟩
def t07423 : Card gx false := ⟨Group104.side07423,Group104.side07423_sound⟩
def t07424 : Card gx false := ⟨Group104.side07424,Group104.side07424_sound⟩
def t07425 : Card gx false := ⟨Group104.side07425,Group104.side07425_sound⟩
def t07426 : Card gx false := ⟨Group104.side07426,Group104.side07426_sound⟩
def t07427 : Card gx false := ⟨Group104.side07427,Group104.side07427_sound⟩
def t07428 : Card gx false := ⟨Group104.side07428,Group104.side07428_sound⟩
def t07429 : Card gx false := ⟨Group104.side07429,Group104.side07429_sound⟩
def t07430 : Card gx false := ⟨Group104.side07430,Group104.side07430_sound⟩
def t07431 : Card gx false := ⟨Group104.side07431,Group104.side07431_sound⟩
def t07432 : Card gx false := ⟨Group104.side07432,Group104.side07432_sound⟩
def t07433 : Card gx false := ⟨Group104.side07433,Group104.side07433_sound⟩
def t07434 : Card gx false := ⟨Group104.side07434,Group104.side07434_sound⟩
def t07435 : Card gx false := ⟨Group104.side07435,Group104.side07435_sound⟩
def t07436 : Card gx false := ⟨Group104.side07436,Group104.side07436_sound⟩
def t07437 : Card gx false := ⟨Group104.side07437,Group104.side07437_sound⟩
def t07438 : Card gx false := ⟨Group104.side07438,Group104.side07438_sound⟩
def t07439 : Card gx false := ⟨Group104.side07439,Group104.side07439_sound⟩
def t07440 : Card gx false := ⟨Group104.side07440,Group104.side07440_sound⟩
def t07441 : Card gx false := ⟨Group104.side07441,Group104.side07441_sound⟩
def t07442 : Card gx false := ⟨Group104.side07442,Group104.side07442_sound⟩
def t07443 : Card gx false := ⟨Group104.side07443,Group104.side07443_sound⟩
def t07444 : Card gx false := ⟨Group104.side07444,Group104.side07444_sound⟩
def t07445 : Card gx false := ⟨Group104.side07445,Group104.side07445_sound⟩
def t07446 : Card gx false := ⟨Group104.side07446,Group104.side07446_sound⟩
def t07447 : Card gx false := ⟨Group104.side07447,Group104.side07447_sound⟩
def t07448 : Card gx false := ⟨Group104.side07448,Group104.side07448_sound⟩
def t07449 : Card gx false := ⟨Group104.side07449,Group104.side07449_sound⟩
def t07450 : Card gx false := ⟨Group104.side07450,Group104.side07450_sound⟩
def t07451 : Card gx false := ⟨Group104.side07451,Group104.side07451_sound⟩
def t07452 : Card gx false := ⟨Group104.side07452,Group104.side07452_sound⟩
def t07453 : Card gx false := ⟨Group104.side07453,Group104.side07453_sound⟩
def t07454 : Card gx false := ⟨Group104.side07454,Group104.side07454_sound⟩
def t07455 : Card gx false := ⟨Group104.side07455,Group104.side07455_sound⟩
def t07456 : Card gx false := ⟨Group104.side07456,Group104.side07456_sound⟩
def t07457 : Card gx false := ⟨Group104.side07457,Group104.side07457_sound⟩
def t07458 : Card gx false := ⟨Group104.side07458,Group104.side07458_sound⟩
def t07459 : Card gx false := ⟨Group104.side07459,Group104.side07459_sound⟩
def t07460 : Card gx false := ⟨Group104.side07460,Group104.side07460_sound⟩
def t07461 : Card gx false := ⟨Group104.side07461,Group104.side07461_sound⟩
def t07462 : Card gx false := ⟨Group104.side07462,Group104.side07462_sound⟩
def t07463 : Card gx false := ⟨Group104.side07463,Group104.side07463_sound⟩
def t07464 : Card gx false := ⟨Group104.side07464,Group104.side07464_sound⟩
def t07465 : Card gx false := ⟨Group104.side07465,Group104.side07465_sound⟩
def t07466 : Card gx false := ⟨Group104.side07466,Group104.side07466_sound⟩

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
(.stop 95 t07001 t07002)
(.left false 62500000000000000000000000
(.stop 95 t07003 t07002)
(.left true 32958984375000000000000000
(.stop 95 t07004 t07002)
(.stop 95 t07005 t07002))))
(.left true 9765625000000000000000000
(.right true 23203125000000000000000000
(.stop 95 t07001 t07006)
(.stop 95 t07001 t07007))
(.left false 62500000000000000000000000
(.right true 23203125000000000000000000
(.stop 95 t07003 t07006)
(.stop 95 t07003 t07007))
(.right true 23203125000000000000000000
(.stop 95 t07008 t07006)
(.stop 95 t07008 t07007)))))
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 95 t07001 t07009)
(.left false 62500000000000000000000000
(.stop 95 t07003 t07009)
(.left true 32958984375000000000000000
(.stop 95 t07004 t07009)
(.stop 95 t07005 t07009))))
(.left true 9765625000000000000000000
(.right true 23203125000000000000000000
(.stop 95 t07001 t07010)
(.stop 95 t07001 t07011))
(.right true 23203125000000000000000000
(.left false 62500000000000000000000000
(.left true 32958984375000000000000000
(.stop 95 t07012 t07010)
(.stop 95 t07013 t07010))
(.left true 32958984375000000000000000
(.stop 95 t07004 t07010)
(.stop 95 t07005 t07010)))
(.left false 62500000000000000000000000
(.left true 32958984375000000000000000
(.stop 95 t07012 t07011)
(.stop 95 t07013 t07011))
(.left true 32958984375000000000000000
(.stop 95 t07004 t07011)
(.stop 95 t07005 t07011)))))))
(.right false 83000000000000000000000000
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07014 t07002)
(.right true 23203125000000000000000000
(.stop 95 t07014 t07006)
(.stop 95 t07014 t07007)))
(.left false 187500000000000000000000000
(.right true 6875000000000000000000000
(.left true 32958984375000000000000000
(.stop 95 t07015 t07002)
(.stop 95 t07016 t07002))
(.right true 23203125000000000000000000
(.stop 95 t07017 t07006)
(.stop 95 t07017 t07007)))
(.right true 6875000000000000000000000
(.stop 95 t07018 t07002)
(.right true 23203125000000000000000000
(.stop 95 t07018 t07006)
(.stop 95 t07018 t07007)))))
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07014 t07009)
(.right true 23203125000000000000000000
(.stop 95 t07014 t07010)
(.stop 95 t07014 t07011)))
(.right true 6875000000000000000000000
(.left false 187500000000000000000000000
(.left true 32958984375000000000000000
(.stop 95 t07015 t07009)
(.stop 95 t07016 t07009))
(.stop 95 t07018 t07009))
(.left false 187500000000000000000000000
(.right true 23203125000000000000000000
(.left true 32958984375000000000000000
(.stop 95 t07015 t07010)
(.stop 95 t07016 t07010))
(.right false 124500000000000000000000000
(.stop 127 t07017 t07019)
(.stop 127 t07017 t07020)))
(.right true 23203125000000000000000000
(.left true 32958984375000000000000000
(.stop 95 t07021 t07010)
(.stop 95 t07022 t07010))
(.right false 124500000000000000000000000
(.stop 127 t07018 t07019)
(.stop 127 t07018 t07020))))))))
(.left false 125000000000000000000000000
(.right false 249000000000000000000000000
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07001 t07023)
(.right true 23203125000000000000000000
(.stop 95 t07001 t07024)
(.stop 95 t07001 t07025)))
(.left false 62500000000000000000000000
(.left true 32958984375000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07012 t07023)
(.right true 23203125000000000000000000
(.stop 95 t07012 t07024)
(.stop 95 t07012 t07025)))
(.stop 127 t07013 t07026))
(.left true 32958984375000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07004 t07023)
(.right true 23203125000000000000000000
(.stop 95 t07004 t07024)
(.stop 95 t07004 t07025)))
(.right true 6875000000000000000000000
(.stop 95 t07005 t07023)
(.stop 127 t07005 t07027)))))
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07001 t07028)
(.right true 23203125000000000000000000
(.stop 95 t07001 t07029)
(.stop 95 t07001 t07030)))
(.left false 62500000000000000000000000
(.left true 32958984375000000000000000
(.stop 159 t07012 t07031)
(.stop 127 t07013 t07031))
(.left true 32958984375000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07004 t07028)
(.right true 23203125000000000000000000
(.stop 95 t07004 t07029)
(.stop 95 t07004 t07030)))
(.stop 127 t07005 t07031)))))
(.right false 249000000000000000000000000
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07014 t07023)
(.right true 23203125000000000000000000
(.stop 95 t07014 t07024)
(.stop 95 t07014 t07025)))
(.left false 187500000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07017 t07023)
(.left true 32958984375000000000000000
(.right true 23203125000000000000000000
(.stop 95 t07015 t07024)
(.stop 95 t07015 t07025))
(.right true 23203125000000000000000000
(.stop 95 t07016 t07024)
(.stop 95 t07016 t07025))))
(.right true 6875000000000000000000000
(.stop 95 t07018 t07023)
(.right true 23203125000000000000000000
(.stop 127 t07018 t07024)
(.left true 32958984375000000000000000
(.stop 95 t07021 t07025)
(.stop 95 t07022 t07025))))))
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07014 t07028)
(.right true 23203125000000000000000000
(.stop 95 t07014 t07029)
(.stop 95 t07014 t07030)))
(.left false 187500000000000000000000000
(.left true 32958984375000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07015 t07028)
(.right true 23203125000000000000000000
(.stop 95 t07015 t07029)
(.stop 95 t07015 t07030)))
(.right true 6875000000000000000000000
(.stop 95 t07016 t07028)
(.stop 127 t07016 t07032)))
(.left true 32958984375000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07021 t07028)
(.stop 127 t07021 t07032))
(.right true 6875000000000000000000000
(.stop 95 t07022 t07028)
(.stop 127 t07022 t07032))))))))
(.left true 263671875000000000000000000
(.left false 125000000000000000000000000
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.right false 83000000000000000000000000
(.stop 127 t07033 t07034)
(.left false 62500000000000000000000000
(.stop 127 t07035 t07036)
(.stop 127 t07037 t07036)))
(.left false 62500000000000000000000000
(.stop 95 t07038 t07039)
(.stop 159 t07040 t07039)))
(.left true 152587890625000000000000000
(.right false 249000000000000000000000000
(.left false 62500000000000000000000000
(.stop 127 t07035 t07026)
(.stop 127 t07037 t07026))
(.stop 159 t07033 t07031))
(.left false 62500000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t07038 t07026)
(.stop 95 t07038 t07031))
(.right false 249000000000000000000000000
(.stop 127 t07040 t07026)
(.stop 127 t07040 t07031)))))
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.left false 187500000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07041 t07002)
(.stop 95 t07041 t07042))
(.right true 6875000000000000000000000
(.stop 95 t07041 t07009)
(.stop 127 t07041 t07043)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07044 t07002)
(.stop 127 t07044 t07042))
(.right true 6875000000000000000000000
(.stop 95 t07044 t07009)
(.right true 23203125000000000000000000
(.stop 95 t07044 t07010)
(.stop 95 t07044 t07011)))))
(.left false 187500000000000000000000000
(.right false 83000000000000000000000000
(.stop 127 t07045 t07034)
(.left true 203094482421875000000000000
(.stop 95 t07046 t07036)
(.stop 95 t07047 t07036)))
(.right false 83000000000000000000000000
(.left true 203094482421875000000000000
(.stop 95 t07048 t07034)
(.stop 95 t07049 t07034))
(.left true 203094482421875000000000000
(.stop 95 t07048 t07036)
(.stop 95 t07049 t07036)))))
(.left true 152587890625000000000000000
(.left false 187500000000000000000000000
(.right false 249000000000000000000000000
(.left true 111236572265625000000000000
(.stop 95 t07050 t07026)
(.stop 95 t07051 t07026))
(.stop 127 t07041 t07031))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07044 t07023)
(.left true 111236572265625000000000000
(.stop 95 t07052 t07027)
(.stop 95 t07053 t07027)))
(.left true 111236572265625000000000000
(.stop 127 t07052 t07031)
(.stop 95 t07053 t07031))))
(.left false 187500000000000000000000000
(.right false 249000000000000000000000000
(.left true 203094482421875000000000000
(.stop 95 t07046 t07026)
(.stop 95 t07047 t07026))
(.stop 255 t07045 t07031))
(.right false 249000000000000000000000000
(.left true 203094482421875000000000000
(.stop 95 t07048 t07026)
(.stop 95 t07049 t07026))
(.left true 203094482421875000000000000
(.stop 95 t07048 t07031)
(.stop 95 t07049 t07031)))))))
(.left false 125000000000000000000000000
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t07054 t07039)
(.left true 335235595703125000000000000
(.stop 95 t07055 t07039)
(.stop 95 t07056 t07039)))
(.left false 62500000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t07057 t07058)
(.stop 95 t07059 t07058))
(.left true 335235595703125000000000000
(.stop 95 t07055 t07058)
(.stop 95 t07056 t07058))))
(.right false 166000000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t07060 t07039)
(.left false 62500000000000000000000000
(.stop 63 t07061 t07039)
(.stop 63 t07062 t07039)))
(.left true 514984130859375000000000000
(.left false 62500000000000000000000000
(.stop 95 t07063 t07058)
(.stop 95 t07064 t07058))
(.left false 62500000000000000000000000
(.stop 63 t07061 t07058)
(.stop 95 t07062 t07058)))))
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.left false 187500000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t07065 t07039)
(.stop 95 t07066 t07039))
(.left true 335235595703125000000000000
(.stop 95 t07067 t07039)
(.stop 95 t07068 t07039)))
(.left false 187500000000000000000000000
(.left true 335235595703125000000000000
(.stop 127 t07065 t07058)
(.right false 249000000000000000000000000
(.stop 95 t07066 t07026)
(.stop 95 t07066 t07031)))
(.left true 335235595703125000000000000
(.right false 249000000000000000000000000
(.stop 95 t07067 t07026)
(.stop 95 t07067 t07031))
(.right false 249000000000000000000000000
(.stop 95 t07068 t07026)
(.stop 127 t07068 t07031)))))
(.left false 187500000000000000000000000
(.right false 166000000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t07069 t07039)
(.stop 95 t07070 t07039))
(.left true 514984130859375000000000000
(.right false 249000000000000000000000000
(.stop 95 t07069 t07026)
(.stop 95 t07069 t07031))
(.stop 95 t07070 t07058)))
(.right false 166000000000000000000000000
(.left true 514984130859375000000000000
(.stop 95 t07071 t07039)
(.left true 568218231201171875000000000
(.stop 95 t07072 t07039)
(.stop 95 t07073 t07039)))
(.left true 514984130859375000000000000
(.right false 249000000000000000000000000
(.stop 95 t07071 t07026)
(.left true 465183258056640625000000000
(.stop 95 t07074 t07031)
(.stop 95 t07075 t07031)))
(.left true 568218231201171875000000000
(.stop 95 t07072 t07058)
(.right false 249000000000000000000000000
(.stop 95 t07073 t07026)
(.stop 95 t07073 t07031))))))))))
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.left false 375000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 95 t07076 t07002)
(.left true 32958984375000000000000000
(.stop 95 t07077 t07002)
(.stop 95 t07078 t07002)))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 95 t07076 t07006)
(.stop 127 t07079 t07006))
(.stop 127 t07080 t07007)))
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 95 t07076 t07009)
(.left true 32958984375000000000000000
(.stop 95 t07077 t07009)
(.stop 95 t07078 t07009)))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 95 t07076 t07010)
(.left true 32958984375000000000000000
(.stop 95 t07077 t07010)
(.stop 95 t07078 t07010)))
(.right false 124500000000000000000000000
(.left true 9765625000000000000000000
(.stop 95 t07076 t07019)
(.stop 127 t07079 t07019))
(.left true 9765625000000000000000000
(.stop 95 t07076 t07020)
(.left true 32958984375000000000000000
(.stop 95 t07077 t07020)
(.stop 95 t07078 t07020)))))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07081 t07002)
(.right true 23203125000000000000000000
(.stop 95 t07081 t07006)
(.stop 127 t07081 t07007)))
(.right true 6875000000000000000000000
(.stop 95 t07081 t07009)
(.right true 23203125000000000000000000
(.right false 124500000000000000000000000
(.stop 95 t07081 t07082)
(.stop 127 t07081 t07083))
(.right false 124500000000000000000000000
(.stop 127 t07081 t07019)
(.stop 127 t07081 t07020))))))
(.left false 375000000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 9765625000000000000000000
(.stop 95 t07076 t07023)
(.stop 95 t07079 t07023))
(.right true 23203125000000000000000000
(.left true 9765625000000000000000000
(.stop 95 t07076 t07024)
(.left true 32958984375000000000000000
(.stop 95 t07077 t07024)
(.stop 95 t07078 t07024)))
(.left true 9765625000000000000000000
(.stop 95 t07076 t07025)
(.left true 32958984375000000000000000
(.stop 95 t07077 t07025)
(.right false 207500000000000000000000000
(.stop 127 t07078 t07084)
(.stop 127 t07078 t07085))))))
(.left true 9765625000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07076 t07028)
(.right true 23203125000000000000000000
(.stop 95 t07076 t07029)
(.stop 95 t07076 t07030)))
(.left true 32958984375000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07077 t07028)
(.right true 23203125000000000000000000
(.stop 95 t07077 t07029)
(.stop 127 t07077 t07030)))
(.right true 6875000000000000000000000
(.stop 95 t07078 t07028)
(.right true 23203125000000000000000000
(.stop 95 t07078 t07029)
(.stop 127 t07078 t07030))))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07081 t07023)
(.right true 23203125000000000000000000
(.stop 127 t07081 t07024)
(.right false 207500000000000000000000000
(.stop 127 t07081 t07084)
(.stop 127 t07081 t07085))))
(.right true 6875000000000000000000000
(.stop 95 t07081 t07028)
(.right true 23203125000000000000000000
(.stop 127 t07081 t07029)
(.left true 9765625000000000000000000
(.stop 95 t07086 t07030)
(.stop 127 t07087 t07030)))))))
(.left true 263671875000000000000000000
(.left false 375000000000000000000000000
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07088 t07002)
(.left false 312500000000000000000000000
(.right true 23203125000000000000000000
(.stop 95 t07089 t07006)
(.stop 95 t07089 t07007))
(.right true 23203125000000000000000000
(.stop 95 t07090 t07006)
(.stop 95 t07090 t07007))))
(.right true 6875000000000000000000000
(.stop 95 t07088 t07009)
(.right true 23203125000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t07089 t07010)
(.stop 95 t07090 t07010))
(.left false 312500000000000000000000000
(.stop 95 t07089 t07011)
(.stop 127 t07090 t07011)))))
(.left false 312500000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07091 t07002)
(.left true 203094482421875000000000000
(.stop 95 t07092 t07042)
(.stop 95 t07093 t07042)))
(.right true 6875000000000000000000000
(.stop 95 t07091 t07009)
(.left true 203094482421875000000000000
(.stop 95 t07092 t07043)
(.stop 95 t07093 t07043))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07094 t07002)
(.right true 23203125000000000000000000
(.stop 95 t07094 t07006)
(.stop 127 t07094 t07007)))
(.right true 6875000000000000000000000
(.stop 95 t07094 t07009)
(.right true 23203125000000000000000000
(.stop 127 t07094 t07010)
(.stop 127 t07094 t07011))))))
(.left true 152587890625000000000000000
(.right false 249000000000000000000000000
(.left false 312500000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07089 t07023)
(.right true 23203125000000000000000000
(.stop 95 t07089 t07024)
(.stop 127 t07089 t07025)))
(.right true 6875000000000000000000000
(.stop 95 t07090 t07023)
(.right true 23203125000000000000000000
(.stop 95 t07090 t07024)
(.stop 127 t07090 t07025))))
(.left false 312500000000000000000000000
(.left true 111236572265625000000000000
(.stop 127 t07095 t07031)
(.stop 127 t07096 t07031))
(.right true 6875000000000000000000000
(.stop 95 t07090 t07028)
(.right true 23203125000000000000000000
(.stop 95 t07090 t07029)
(.stop 127 t07090 t07030)))))
(.left false 312500000000000000000000000
(.right false 249000000000000000000000000
(.left true 203094482421875000000000000
(.stop 127 t07092 t07026)
(.stop 127 t07093 t07026))
(.left true 203094482421875000000000000
(.stop 127 t07092 t07031)
(.stop 127 t07093 t07031)))
(.right false 249000000000000000000000000
(.left true 203094482421875000000000000
(.stop 127 t07097 t07026)
(.stop 127 t07098 t07026))
(.left true 203094482421875000000000000
(.stop 127 t07097 t07031)
(.stop 127 t07098 t07031))))))
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07099 t07002)
(.right true 23203125000000000000000000
(.stop 95 t07099 t07006)
(.stop 95 t07099 t07007)))
(.right true 6875000000000000000000000
(.left true 203094482421875000000000000
(.stop 95 t07100 t07002)
(.stop 95 t07101 t07002))
(.right true 23203125000000000000000000
(.left true 203094482421875000000000000
(.stop 95 t07100 t07006)
(.stop 95 t07101 t07006))
(.left false 437500000000000000000000000
(.stop 127 t07102 t07007)
(.stop 127 t07103 t07007)))))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07099 t07009)
(.right true 23203125000000000000000000
(.stop 95 t07099 t07010)
(.right false 124500000000000000000000000
(.stop 127 t07099 t07019)
(.stop 127 t07099 t07020))))
(.right true 6875000000000000000000000
(.left true 203094482421875000000000000
(.stop 95 t07100 t07009)
(.stop 95 t07101 t07009))
(.right true 23203125000000000000000000
(.left true 203094482421875000000000000
(.stop 95 t07100 t07010)
(.stop 95 t07101 t07010))
(.right false 124500000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t07102 t07019)
(.stop 127 t07103 t07019))
(.left true 203094482421875000000000000
(.stop 95 t07100 t07020)
(.stop 127 t07101 t07020)))))))
(.right false 249000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07099 t07023)
(.right true 23203125000000000000000000
(.stop 127 t07099 t07024)
(.right false 207500000000000000000000000
(.stop 127 t07099 t07084)
(.stop 127 t07099 t07085))))
(.right true 6875000000000000000000000
(.left true 203094482421875000000000000
(.stop 95 t07100 t07023)
(.stop 95 t07101 t07023))
(.left true 203094482421875000000000000
(.right true 23203125000000000000000000
(.stop 95 t07100 t07024)
(.stop 127 t07100 t07025))
(.left false 437500000000000000000000000
(.stop 127 t07104 t07027)
(.stop 127 t07105 t07027)))))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07099 t07028)
(.right true 23203125000000000000000000
(.stop 127 t07099 t07029)
(.stop 127 t07099 t07030)))
(.left true 203094482421875000000000000
(.right true 6875000000000000000000000
(.stop 95 t07100 t07028)
(.left false 437500000000000000000000000
(.stop 127 t07106 t07032)
(.stop 127 t07107 t07032)))
(.left false 437500000000000000000000000
(.stop 127 t07104 t07031)
(.stop 127 t07105 t07031)))))))
(.left false 375000000000000000000000000
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.left false 312500000000000000000000000
(.left true 335235595703125000000000000
(.right false 83000000000000000000000000
(.stop 95 t07108 t07034)
(.stop 127 t07108 t07036))
(.right false 83000000000000000000000000
(.stop 95 t07109 t07034)
(.stop 127 t07109 t07036)))
(.left true 335235595703125000000000000
(.right false 83000000000000000000000000
(.stop 127 t07110 t07034)
(.right true 6875000000000000000000000
(.stop 95 t07110 t07009)
(.stop 127 t07110 t07043)))
(.right false 83000000000000000000000000
(.stop 127 t07111 t07034)
(.right true 6875000000000000000000000
(.stop 95 t07111 t07009)
(.stop 191 t07111 t07043)))))
(.left false 312500000000000000000000000
(.left true 335235595703125000000000000
(.right false 249000000000000000000000000
(.stop 127 t07108 t07026)
(.stop 127 t07108 t07031))
(.right false 249000000000000000000000000
(.stop 159 t07109 t07026)
(.left false 281250000000000000000000000
(.stop 127 t07112 t07031)
(.stop 127 t07113 t07031))))
(.right false 249000000000000000000000000
(.left true 335235595703125000000000000
(.right true 6875000000000000000000000
(.stop 95 t07110 t07023)
(.stop 127 t07110 t07027))
(.right true 6875000000000000000000000
(.stop 95 t07111 t07023)
(.right true 23203125000000000000000000
(.stop 95 t07111 t07024)
(.stop 127 t07111 t07025))))
(.left true 335235595703125000000000000
(.stop 159 t07110 t07031)
(.left true 375423431396484375000000000
(.stop 127 t07114 t07031)
(.stop 127 t07115 t07031))))))
(.left false 312500000000000000000000000
(.right false 166000000000000000000000000
(.left true 514984130859375000000000000
(.right false 83000000000000000000000000
(.stop 127 t07116 t07034)
(.stop 127 t07116 t07036))
(.left true 568218231201171875000000000
(.right false 83000000000000000000000000
(.stop 127 t07117 t07034)
(.stop 127 t07117 t07036))
(.left false 281250000000000000000000000
(.stop 95 t07118 t07039)
(.right false 83000000000000000000000000
(.stop 95 t07119 t07034)
(.stop 127 t07119 t07036)))))
(.left true 514984130859375000000000000
(.right false 249000000000000000000000000
(.left true 465183258056640625000000000
(.stop 95 t07120 t07026)
(.stop 95 t07121 t07026))
(.left true 465183258056640625000000000
(.stop 127 t07120 t07031)
(.stop 127 t07121 t07031)))
(.right false 249000000000000000000000000
(.left true 568218231201171875000000000
(.stop 127 t07117 t07026)
(.left false 281250000000000000000000000
(.stop 95 t07118 t07026)
(.stop 127 t07119 t07026)))
(.left true 568218231201171875000000000
(.stop 95 t07117 t07031)
(.left false 281250000000000000000000000
(.stop 95 t07118 t07031)
(.stop 95 t07119 t07031))))))
(.right false 166000000000000000000000000
(.left true 514984130859375000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t07122 t07002)
(.stop 159 t07122 t07042))
(.right true 6875000000000000000000000
(.stop 127 t07122 t07009)
(.left true 465183258056640625000000000
(.stop 95 t07123 t07043)
(.stop 95 t07124 t07043))))
(.right false 83000000000000000000000000
(.left true 568218231201171875000000000
(.left false 343750000000000000000000000
(.stop 95 t07125 t07034)
(.stop 127 t07126 t07034))
(.left false 343750000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07127 t07002)
(.stop 95 t07127 t07042))
(.right true 6875000000000000000000000
(.stop 127 t07128 t07002)
(.stop 127 t07128 t07042))))
(.left true 568218231201171875000000000
(.left false 343750000000000000000000000
(.stop 95 t07125 t07036)
(.stop 127 t07126 t07036))
(.left false 343750000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07127 t07009)
(.stop 95 t07127 t07043))
(.right true 6875000000000000000000000
(.stop 127 t07128 t07009)
(.stop 127 t07128 t07043))))))
(.left true 514984130859375000000000000
(.right false 249000000000000000000000000
(.left true 465183258056640625000000000
(.stop 127 t07123 t07026)
(.stop 159 t07124 t07026))
(.left true 465183258056640625000000000
(.stop 159 t07123 t07031)
(.left false 343750000000000000000000000
(.stop 127 t07129 t07031)
(.stop 127 t07130 t07031))))
(.right false 249000000000000000000000000
(.left true 568218231201171875000000000
(.left false 343750000000000000000000000
(.stop 95 t07125 t07026)
(.stop 127 t07126 t07026))
(.left false 343750000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07127 t07023)
(.stop 127 t07127 t07027))
(.right true 6875000000000000000000000
(.stop 127 t07128 t07023)
(.stop 159 t07128 t07027))))
(.left true 568218231201171875000000000
(.left false 343750000000000000000000000
(.stop 95 t07125 t07031)
(.stop 127 t07126 t07031))
(.left false 343750000000000000000000000
(.stop 159 t07127 t07031)
(.right true 6875000000000000000000000
(.stop 127 t07128 t07028)
(.stop 159 t07128 t07032)))))))))
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 437500000000000000000000000
(.left true 335235595703125000000000000
(.right true 6875000000000000000000000
(.stop 95 t07131 t07002)
(.stop 127 t07131 t07042))
(.right true 6875000000000000000000000
(.stop 95 t07132 t07002)
(.stop 159 t07132 t07042)))
(.left true 335235595703125000000000000
(.right true 6875000000000000000000000
(.stop 95 t07133 t07002)
(.stop 159 t07133 t07042))
(.right true 6875000000000000000000000
(.stop 127 t07134 t07002)
(.right true 23203125000000000000000000
(.stop 127 t07134 t07006)
(.stop 127 t07134 t07007)))))
(.left false 437500000000000000000000000
(.left true 335235595703125000000000000
(.right true 6875000000000000000000000
(.stop 95 t07131 t07009)
(.right true 23203125000000000000000000
(.stop 95 t07131 t07010)
(.stop 127 t07131 t07011)))
(.right true 6875000000000000000000000
(.stop 95 t07132 t07009)
(.right true 23203125000000000000000000
(.stop 127 t07132 t07010)
(.stop 127 t07132 t07011))))
(.right true 6875000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t07133 t07009)
(.stop 127 t07134 t07009))
(.left true 335235595703125000000000000
(.right true 23203125000000000000000000
(.stop 95 t07133 t07010)
(.stop 127 t07133 t07011))
(.right true 23203125000000000000000000
(.stop 127 t07134 t07010)
(.stop 127 t07134 t07011))))))
(.right false 249000000000000000000000000
(.left false 437500000000000000000000000
(.left true 335235595703125000000000000
(.right true 6875000000000000000000000
(.stop 95 t07131 t07023)
(.right true 23203125000000000000000000
(.stop 95 t07131 t07024)
(.stop 127 t07131 t07025)))
(.right true 6875000000000000000000000
(.stop 95 t07132 t07023)
(.right true 23203125000000000000000000
(.stop 127 t07132 t07024)
(.stop 159 t07132 t07025))))
(.left true 335235595703125000000000000
(.right true 6875000000000000000000000
(.stop 95 t07133 t07023)
(.right true 23203125000000000000000000
(.stop 95 t07133 t07024)
(.stop 127 t07133 t07025)))
(.right true 6875000000000000000000000
(.stop 127 t07134 t07023)
(.right true 23203125000000000000000000
(.stop 127 t07134 t07024)
(.stop 159 t07134 t07025)))))
(.left false 437500000000000000000000000
(.left true 335235595703125000000000000
(.stop 159 t07131 t07031)
(.right true 6875000000000000000000000
(.stop 95 t07132 t07028)
(.left true 375423431396484375000000000
(.stop 127 t07135 t07032)
(.stop 159 t07136 t07032))))
(.left true 335235595703125000000000000
(.right true 6875000000000000000000000
(.stop 95 t07133 t07028)
(.stop 159 t07133 t07032))
(.right true 6875000000000000000000000
(.stop 127 t07134 t07028)
(.right true 23203125000000000000000000
(.stop 127 t07134 t07029)
(.stop 159 t07134 t07030)))))))
(.right false 166000000000000000000000000
(.left false 437500000000000000000000000
(.left true 514984130859375000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t07137 t07002)
(.right true 23203125000000000000000000
(.stop 127 t07137 t07006)
(.stop 127 t07137 t07007)))
(.right true 6875000000000000000000000
(.stop 159 t07137 t07009)
(.right true 23203125000000000000000000
(.stop 159 t07137 t07010)
(.stop 159 t07137 t07011))))
(.right false 83000000000000000000000000
(.left true 568218231201171875000000000
(.right true 6875000000000000000000000
(.stop 159 t07138 t07002)
(.left false 406250000000000000000000000
(.stop 127 t07139 t07042)
(.stop 127 t07140 t07042)))
(.right true 6875000000000000000000000
(.left false 406250000000000000000000000
(.stop 159 t07141 t07002)
(.stop 159 t07142 t07002))
(.left false 406250000000000000000000000
(.stop 159 t07141 t07042)
(.right true 23203125000000000000000000
(.stop 127 t07142 t07006)
(.stop 95 t07142 t07007)))))
(.left true 568218231201171875000000000
(.right true 6875000000000000000000000
(.stop 159 t07138 t07009)
(.right true 23203125000000000000000000
(.stop 127 t07138 t07010)
(.stop 127 t07138 t07011)))
(.right true 6875000000000000000000000
(.left false 406250000000000000000000000
(.stop 159 t07141 t07009)
(.stop 159 t07142 t07009))
(.left false 406250000000000000000000000
(.right true 23203125000000000000000000
(.stop 127 t07141 t07010)
(.stop 95 t07141 t07011))
(.right true 23203125000000000000000000
(.stop 127 t07142 t07010)
(.stop 95 t07142 t07011)))))))
(.left true 514984130859375000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t07143 t07002)
(.right true 23203125000000000000000000
(.stop 159 t07143 t07006)
(.stop 127 t07143 t07007)))
(.right true 6875000000000000000000000
(.stop 191 t07143 t07009)
(.right true 23203125000000000000000000
(.left true 465183258056640625000000000
(.stop 127 t07144 t07010)
(.stop 127 t07145 t07010))
(.left true 465183258056640625000000000
(.stop 127 t07144 t07011)
(.stop 127 t07145 t07011)))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t07146 t07002)
(.left false 468750000000000000000000000
(.stop 191 t07147 t07002)
(.stop 191 t07148 t07002)))
(.left true 568218231201171875000000000
(.right true 23203125000000000000000000
(.stop 159 t07146 t07006)
(.stop 127 t07146 t07007))
(.right true 23203125000000000000000000
(.left false 468750000000000000000000000
(.stop 127 t07147 t07006)
(.stop 159 t07148 t07006))
(.stop 127 t07149 t07007))))
(.right true 6875000000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t07146 t07009)
(.left false 468750000000000000000000000
(.stop 191 t07147 t07009)
(.stop 255 t07148 t07009)))
(.right true 23203125000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t07146 t07010)
(.left false 468750000000000000000000000
(.stop 159 t07147 t07010)
(.stop 159 t07148 t07010)))
(.left true 568218231201171875000000000
(.stop 159 t07146 t07011)
(.stop 191 t07149 t07011)))))))
(.left false 437500000000000000000000000
(.left true 514984130859375000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t07137 t07023)
(.left true 465183258056640625000000000
(.stop 159 t07150 t07027)
(.right true 23203125000000000000000000
(.stop 127 t07151 t07024)
(.stop 127 t07151 t07025))))
(.left true 465183258056640625000000000
(.right true 6875000000000000000000000
(.stop 95 t07150 t07028)
(.stop 191 t07150 t07032))
(.right true 6875000000000000000000000
(.stop 127 t07151 t07028)
(.left false 406250000000000000000000000
(.stop 127 t07152 t07032)
(.stop 159 t07153 t07032)))))
(.right false 249000000000000000000000000
(.left true 568218231201171875000000000
(.right true 6875000000000000000000000
(.stop 159 t07138 t07023)
(.left false 406250000000000000000000000
(.stop 127 t07139 t07027)
(.stop 159 t07140 t07027)))
(.left false 406250000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t07141 t07023)
(.right true 23203125000000000000000000
(.stop 127 t07141 t07024)
(.stop 95 t07141 t07025)))
(.right true 6875000000000000000000000
(.stop 159 t07142 t07023)
(.right true 23203125000000000000000000
(.stop 159 t07142 t07024)
(.stop 127 t07142 t07025)))))
(.left true 568218231201171875000000000
(.left false 406250000000000000000000000
(.stop 127 t07139 t07031)
(.stop 159 t07140 t07031))
(.left false 406250000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t07141 t07028)
(.right true 23203125000000000000000000
(.stop 127 t07141 t07029)
(.stop 127 t07141 t07030)))
(.right true 6875000000000000000000000
(.stop 159 t07142 t07028)
(.right true 23203125000000000000000000
(.stop 159 t07142 t07029)
(.stop 127 t07142 t07030)))))))
(.left true 514984130859375000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 191 t07143 t07023)
(.right true 23203125000000000000000000
(.left true 465183258056640625000000000
(.stop 127 t07144 t07024)
(.stop 127 t07145 t07024))
(.left true 465183258056640625000000000
(.stop 127 t07144 t07025)
(.stop 159 t07145 t07025))))
(.left true 465183258056640625000000000
(.right true 6875000000000000000000000
(.stop 127 t07144 t07028)
(.stop 255 t07144 t07032))
(.right true 6875000000000000000000000
(.stop 127 t07145 t07028)
(.right true 23203125000000000000000000
(.stop 127 t07145 t07029)
(.stop 191 t07145 t07030)))))
(.right false 249000000000000000000000000
(.left true 568218231201171875000000000
(.right true 6875000000000000000000000
(.stop 159 t07146 t07023)
(.right true 23203125000000000000000000
(.stop 159 t07146 t07024)
(.stop 191 t07146 t07025)))
(.right true 6875000000000000000000000
(.left false 468750000000000000000000000
(.stop 191 t07147 t07023)
(.stop 191 t07148 t07023))
(.left false 468750000000000000000000000
(.right true 23203125000000000000000000
(.stop 159 t07147 t07024)
(.stop 127 t07147 t07025))
(.right true 23203125000000000000000000
(.stop 159 t07148 t07024)
(.stop 127 t07148 t07025)))))
(.left true 568218231201171875000000000
(.right true 6875000000000000000000000
(.stop 159 t07146 t07028)
(.left false 468750000000000000000000000
(.stop 159 t07154 t07032)
(.stop 159 t07155 t07032)))
(.left false 468750000000000000000000000
(.right true 6875000000000000000000000
(.stop 191 t07147 t07028)
(.right true 23203125000000000000000000
(.stop 159 t07147 t07029)
(.stop 127 t07147 t07030)))
(.right true 6875000000000000000000000
(.stop 191 t07148 t07028)
(.right true 23203125000000000000000000
(.stop 191 t07148 t07029)
(.stop 159 t07148 t07030))))))))))))))
(.left true 2109375000000000000000000000
(.left false 250000000000000000000000000
(.left true 1220703125000000000000000000
(.left false 125000000000000000000000000
(.left true 889892578125000000000000000
(.left true 749664306640625000000000000
(.left false 62500000000000000000000000
(.stop 63 t07156 t07157)
(.stop 95 t07158 t07157))
(.left false 62500000000000000000000000
(.stop 63 t07159 t07157)
(.stop 63 t07160 t07157)))
(.left true 1046600341796875000000000000
(.stop 63 t07161 t07157)
(.stop 47 t07162 t07157)))
(.left true 889892578125000000000000000
(.left true 749664306640625000000000000
(.left false 187500000000000000000000000
(.right false 166000000000000000000000000
(.stop 95 t07163 t07039)
(.stop 95 t07163 t07058))
(.right false 166000000000000000000000000
(.left true 685443878173828125000000000
(.stop 95 t07164 t07039)
(.stop 95 t07165 t07039))
(.left true 685443878173828125000000000
(.stop 95 t07164 t07058)
(.stop 95 t07165 t07058))))
(.left false 187500000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t07166 t07039)
(.stop 63 t07166 t07058))
(.right false 166000000000000000000000000
(.stop 95 t07167 t07039)
(.stop 95 t07167 t07058))))
(.left true 1046600341796875000000000000
(.left false 187500000000000000000000000
(.stop 47 t07168 t07157)
(.stop 63 t07169 t07157))
(.stop 47 t07170 t07157))))
(.left true 1624755859375000000000000000
(.left false 125000000000000000000000000
(.stop 47 t07171 t07157)
(.stop 47 t07172 t07157))
(.stop 31 t07173 t07157)))
(.left true 1220703125000000000000000000
(.left false 375000000000000000000000000
(.left true 889892578125000000000000000
(.left false 312500000000000000000000000
(.left true 749664306640625000000000000
(.right false 166000000000000000000000000
(.left true 685443878173828125000000000
(.left false 281250000000000000000000000
(.stop 95 t07174 t07039)
(.right false 83000000000000000000000000
(.stop 95 t07175 t07034)
(.stop 95 t07175 t07036)))
(.left false 281250000000000000000000000
(.stop 95 t07176 t07039)
(.right false 83000000000000000000000000
(.stop 95 t07177 t07034)
(.stop 95 t07177 t07036))))
(.left true 685443878173828125000000000
(.left false 281250000000000000000000000
(.stop 127 t07174 t07058)
(.right false 249000000000000000000000000
(.stop 95 t07175 t07026)
(.stop 95 t07175 t07031)))
(.left false 281250000000000000000000000
(.stop 95 t07176 t07058)
(.right false 249000000000000000000000000
(.stop 95 t07177 t07026)
(.stop 95 t07177 t07031)))))
(.right false 166000000000000000000000000
(.left true 817775726318359375000000000
(.stop 127 t07178 t07039)
(.stop 63 t07179 t07039))
(.left true 817775726318359375000000000
(.left false 281250000000000000000000000
(.stop 63 t07180 t07058)
(.stop 95 t07181 t07058))
(.stop 63 t07179 t07058))))
(.left true 749664306640625000000000000
(.right false 166000000000000000000000000
(.left true 685443878173828125000000000
(.left false 343750000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07182 t07002)
(.stop 95 t07182 t07042))
(.right true 6875000000000000000000000
(.stop 95 t07182 t07009)
(.stop 95 t07182 t07043)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t07183 t07002)
(.stop 127 t07183 t07042))
(.right true 6875000000000000000000000
(.stop 159 t07183 t07009)
(.stop 127 t07183 t07043))))
(.left false 343750000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07184 t07002)
(.stop 95 t07184 t07042))
(.right true 6875000000000000000000000
(.stop 95 t07184 t07009)
(.stop 95 t07184 t07043)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t07185 t07002)
(.stop 95 t07185 t07042))
(.right true 6875000000000000000000000
(.stop 159 t07185 t07009)
(.stop 95 t07185 t07043)))))
(.left true 685443878173828125000000000
(.right false 249000000000000000000000000
(.left false 343750000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07182 t07023)
(.stop 95 t07182 t07027))
(.right true 6875000000000000000000000
(.stop 159 t07183 t07023)
(.stop 127 t07183 t07027)))
(.left false 343750000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07182 t07028)
(.stop 95 t07182 t07032))
(.right true 6875000000000000000000000
(.stop 159 t07183 t07028)
(.stop 159 t07183 t07032))))
(.left false 343750000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07184 t07023)
(.stop 95 t07184 t07027))
(.right true 6875000000000000000000000
(.stop 95 t07184 t07028)
(.stop 95 t07184 t07032)))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t07185 t07023)
(.stop 127 t07185 t07027))
(.right true 6875000000000000000000000
(.stop 127 t07185 t07028)
(.stop 127 t07185 t07032))))))
(.right false 166000000000000000000000000
(.left true 817775726318359375000000000
(.left false 343750000000000000000000000
(.stop 95 t07186 t07039)
(.right false 83000000000000000000000000
(.stop 127 t07187 t07034)
(.stop 127 t07187 t07036)))
(.stop 95 t07188 t07039))
(.left true 817775726318359375000000000
(.left false 343750000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t07186 t07026)
(.stop 95 t07186 t07031))
(.right false 249000000000000000000000000
(.stop 127 t07187 t07026)
(.stop 127 t07187 t07031)))
(.stop 95 t07188 t07058)))))
(.left true 1046600341796875000000000000
(.left false 312500000000000000000000000
(.stop 63 t07189 t07157)
(.right false 166000000000000000000000000
(.stop 63 t07190 t07039)
(.stop 63 t07190 t07058)))
(.stop 47 t07191 t07157)))
(.left true 889892578125000000000000000
(.left false 437500000000000000000000000
(.left true 749664306640625000000000000
(.right false 166000000000000000000000000
(.left true 685443878173828125000000000
(.right false 83000000000000000000000000
(.left false 406250000000000000000000000
(.right true 6875000000000000000000000
(.left true 654757022857666015625000000
(.stop 159 t07192 t07002)
(.stop 159 t07193 t07002))
(.stop 191 t07194 t07042))
(.right true 6875000000000000000000000
(.left true 654757022857666015625000000
(.stop 159 t07195 t07002)
(.left false 421875000000000000000000000
(.stop 159 t07196 t07002)
(.stop 159 t07197 t07002)))
(.right true 23203125000000000000000000
(.stop 127 t07198 t07006)
(.stop 95 t07198 t07007))))
(.left false 406250000000000000000000000
(.right true 6875000000000000000000000
(.left true 654757022857666015625000000
(.stop 159 t07192 t07009)
(.stop 159 t07193 t07009))
(.right true 23203125000000000000000000
(.stop 127 t07194 t07010)
(.stop 95 t07194 t07011)))
(.right true 6875000000000000000000000
(.left true 654757022857666015625000000
(.stop 159 t07195 t07009)
(.left false 421875000000000000000000000
(.stop 159 t07196 t07009)
(.stop 191 t07197 t07009)))
(.right true 23203125000000000000000000
(.stop 159 t07198 t07010)
(.stop 95 t07198 t07011)))))
(.left false 406250000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 717074871063232421875000000
(.stop 159 t07199 t07002)
(.stop 127 t07200 t07002))
(.stop 127 t07201 t07042))
(.right true 6875000000000000000000000
(.left true 717074871063232421875000000
(.stop 159 t07199 t07009)
(.stop 127 t07200 t07009))
(.right true 23203125000000000000000000
(.stop 127 t07201 t07010)
(.stop 95 t07201 t07011))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 717074871063232421875000000
(.left false 421875000000000000000000000
(.stop 159 t07202 t07002)
(.stop 159 t07203 t07002))
(.stop 319 t07204 t07002))
(.right true 23203125000000000000000000
(.stop 127 t07205 t07006)
(.stop 95 t07205 t07007)))
(.right true 6875000000000000000000000
(.left true 717074871063232421875000000
(.left false 421875000000000000000000000
(.stop 159 t07202 t07009)
(.stop 159 t07203 t07009))
(.left false 421875000000000000000000000
(.stop 127 t07206 t07009)
(.stop 159 t07207 t07009)))
(.right true 23203125000000000000000000
(.stop 127 t07205 t07010)
(.stop 95 t07205 t07011))))))
(.right false 249000000000000000000000000
(.left true 685443878173828125000000000
(.left false 406250000000000000000000000
(.right true 6875000000000000000000000
(.left true 654757022857666015625000000
(.stop 159 t07192 t07023)
(.stop 159 t07193 t07023))
(.right true 23203125000000000000000000
(.stop 127 t07194 t07024)
(.stop 95 t07194 t07025)))
(.right true 6875000000000000000000000
(.left true 654757022857666015625000000
(.stop 159 t07195 t07023)
(.left false 421875000000000000000000000
(.stop 159 t07196 t07023)
(.stop 159 t07197 t07023)))
(.right true 23203125000000000000000000
(.stop 159 t07198 t07024)
(.stop 95 t07198 t07025))))
(.left false 406250000000000000000000000
(.right true 6875000000000000000000000
(.left true 717074871063232421875000000
(.stop 159 t07199 t07023)
(.stop 127 t07200 t07023))
(.right true 23203125000000000000000000
(.stop 127 t07201 t07024)
(.stop 95 t07201 t07025)))
(.right true 6875000000000000000000000
(.left true 717074871063232421875000000
(.left false 421875000000000000000000000
(.stop 159 t07202 t07023)
(.stop 159 t07203 t07023))
(.stop 255 t07204 t07023))
(.right true 23203125000000000000000000
(.stop 159 t07205 t07024)
(.stop 95 t07205 t07025)))))
(.left true 685443878173828125000000000
(.left false 406250000000000000000000000
(.right true 6875000000000000000000000
(.left true 654757022857666015625000000
(.stop 159 t07192 t07028)
(.stop 159 t07193 t07028))
(.right true 23203125000000000000000000
(.stop 127 t07194 t07029)
(.stop 95 t07194 t07030)))
(.right true 6875000000000000000000000
(.left true 654757022857666015625000000
(.stop 159 t07195 t07028)
(.left false 421875000000000000000000000
(.stop 159 t07196 t07028)
(.stop 159 t07197 t07028)))
(.right true 23203125000000000000000000
(.stop 191 t07198 t07029)
(.stop 127 t07198 t07030))))
(.left false 406250000000000000000000000
(.right true 6875000000000000000000000
(.left true 717074871063232421875000000
(.stop 159 t07199 t07028)
(.stop 127 t07200 t07028))
(.left true 717074871063232421875000000
(.stop 127 t07199 t07032)
(.stop 127 t07200 t07032)))
(.right true 6875000000000000000000000
(.left true 717074871063232421875000000
(.left false 421875000000000000000000000
(.stop 159 t07202 t07028)
(.stop 159 t07203 t07028))
(.stop 255 t07204 t07028))
(.right true 23203125000000000000000000
(.stop 159 t07205 t07029)
(.stop 95 t07205 t07030)))))))
(.right false 166000000000000000000000000
(.left true 817775726318359375000000000
(.left false 406250000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t07208 t07002)
(.stop 95 t07208 t07042))
(.right true 6875000000000000000000000
(.stop 127 t07208 t07009)
(.stop 95 t07208 t07043)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 191 t07209 t07002)
(.stop 95 t07209 t07042))
(.right true 6875000000000000000000000
(.stop 255 t07209 t07009)
(.stop 95 t07209 t07043))))
(.left false 406250000000000000000000000
(.stop 95 t07210 t07039)
(.stop 95 t07211 t07039)))
(.left true 817775726318359375000000000
(.left false 406250000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t07208 t07023)
(.stop 95 t07208 t07027))
(.right true 6875000000000000000000000
(.stop 127 t07208 t07028)
(.stop 95 t07208 t07032)))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 191 t07209 t07023)
(.stop 127 t07209 t07027))
(.right true 6875000000000000000000000
(.stop 191 t07209 t07028)
(.stop 127 t07209 t07032))))
(.left false 406250000000000000000000000
(.stop 95 t07210 t07058)
(.stop 127 t07211 t07058)))))
(.left true 749664306640625000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 685443878173828125000000000
(.right true 6875000000000000000000000
(.left false 468750000000000000000000000
(.left true 654757022857666015625000000
(.stop 191 t07212 t07002)
(.left false 453125000000000000000000000
(.stop 191 t07213 t07002)
(.stop 255 t07214 t07002)))
(.left true 654757022857666015625000000
(.stop 255 t07215 t07002)
(.left false 484375000000000000000000000
(.stop 255 t07216 t07002)
(.stop 255 t07217 t07002))))
(.left false 468750000000000000000000000
(.right true 23203125000000000000000000
(.stop 159 t07218 t07006)
(.stop 95 t07218 t07007))
(.right true 23203125000000000000000000
(.stop 191 t07219 t07006)
(.stop 95 t07219 t07007))))
(.left false 468750000000000000000000000
(.right true 6875000000000000000000000
(.left true 717074871063232421875000000
(.left false 453125000000000000000000000
(.stop 191 t07220 t07002)
(.stop 191 t07221 t07002))
(.left false 453125000000000000000000000
(.stop 159 t07222 t07002)
(.stop 191 t07223 t07002)))
(.right true 23203125000000000000000000
(.stop 127 t07224 t07006)
(.stop 95 t07224 t07007)))
(.right true 6875000000000000000000000
(.left true 717074871063232421875000000
(.left false 484375000000000000000000000
(.stop 255 t07225 t07002)
(.stop 255 t07226 t07002))
(.left false 484375000000000000000000000
(.stop 191 t07227 t07002)
(.stop 255 t07228 t07002)))
(.right true 23203125000000000000000000
(.stop 159 t07229 t07006)
(.stop 95 t07229 t07007)))))
(.left true 685443878173828125000000000
(.right true 6875000000000000000000000
(.left false 468750000000000000000000000
(.left true 654757022857666015625000000
(.stop 255 t07212 t07009)
(.left false 453125000000000000000000000
(.stop 191 t07213 t07009)
(.stop 255 t07214 t07009)))
(.left true 654757022857666015625000000
(.stop 255 t07215 t07009)
(.left false 484375000000000000000000000
(.stop 255 t07216 t07009)
(.stop 255 t07217 t07009))))
(.left false 468750000000000000000000000
(.right true 23203125000000000000000000
(.stop 191 t07218 t07010)
(.stop 95 t07218 t07011))
(.right true 23203125000000000000000000
(.left true 654757022857666015625000000
(.stop 159 t07215 t07010)
(.stop 159 t07230 t07010))
(.stop 95 t07219 t07011))))
(.right true 6875000000000000000000000
(.left false 468750000000000000000000000
(.left true 717074871063232421875000000
(.left false 453125000000000000000000000
(.stop 191 t07220 t07009)
(.stop 191 t07221 t07009))
(.left false 453125000000000000000000000
(.stop 159 t07222 t07009)
(.stop 191 t07223 t07009)))
(.left true 717074871063232421875000000
(.left false 484375000000000000000000000
(.stop 255 t07225 t07009)
(.stop 255 t07226 t07009))
(.left false 484375000000000000000000000
(.stop 191 t07227 t07009)
(.stop 255 t07228 t07009))))
(.left false 468750000000000000000000000
(.right true 23203125000000000000000000
(.stop 159 t07224 t07010)
(.stop 95 t07224 t07011))
(.right true 23203125000000000000000000
(.stop 191 t07229 t07010)
(.stop 95 t07229 t07011))))))
(.right false 249000000000000000000000000
(.left true 685443878173828125000000000
(.right true 6875000000000000000000000
(.left false 468750000000000000000000000
(.left true 654757022857666015625000000
(.stop 191 t07212 t07023)
(.left false 453125000000000000000000000
(.stop 191 t07213 t07023)
(.stop 255 t07214 t07023)))
(.left true 654757022857666015625000000
(.stop 255 t07215 t07023)
(.left false 484375000000000000000000000
(.stop 255 t07216 t07023)
(.stop 255 t07217 t07023))))
(.left false 468750000000000000000000000
(.right true 23203125000000000000000000
(.stop 255 t07218 t07024)
(.stop 127 t07218 t07025))
(.right true 23203125000000000000000000
(.left true 654757022857666015625000000
(.stop 159 t07215 t07024)
(.stop 159 t07230 t07024))
(.stop 127 t07219 t07025))))
(.left false 468750000000000000000000000
(.right true 6875000000000000000000000
(.left true 717074871063232421875000000
(.left false 453125000000000000000000000
(.stop 191 t07220 t07023)
(.stop 191 t07221 t07023))
(.left false 453125000000000000000000000
(.stop 159 t07222 t07023)
(.stop 191 t07223 t07023)))
(.right true 23203125000000000000000000
(.stop 191 t07224 t07024)
(.stop 95 t07224 t07025)))
(.right true 6875000000000000000000000
(.left true 717074871063232421875000000
(.left false 484375000000000000000000000
(.stop 255 t07225 t07023)
(.stop 255 t07226 t07023))
(.left false 484375000000000000000000000
(.stop 191 t07227 t07023)
(.stop 255 t07228 t07023)))
(.right true 23203125000000000000000000
(.stop 255 t07229 t07024)
(.stop 95 t07229 t07025)))))
(.left true 685443878173828125000000000
(.left false 468750000000000000000000000
(.right true 6875000000000000000000000
(.left true 654757022857666015625000000
(.stop 191 t07212 t07028)
(.left false 453125000000000000000000000
(.stop 191 t07213 t07028)
(.stop 255 t07214 t07028)))
(.right true 23203125000000000000000000
(.stop 359 t07218 t07029)
(.stop 127 t07218 t07030)))
(.right true 6875000000000000000000000
(.left true 654757022857666015625000000
(.stop 255 t07215 t07028)
(.left false 484375000000000000000000000
(.stop 255 t07216 t07028)
(.stop 255 t07217 t07028)))
(.right true 23203125000000000000000000
(.left true 654757022857666015625000000
(.stop 159 t07215 t07029)
(.stop 159 t07230 t07029))
(.stop 127 t07219 t07030))))
(.left false 468750000000000000000000000
(.right true 6875000000000000000000000
(.left true 717074871063232421875000000
(.left false 453125000000000000000000000
(.stop 191 t07220 t07028)
(.stop 191 t07221 t07028))
(.left false 453125000000000000000000000
(.stop 159 t07222 t07028)
(.stop 191 t07223 t07028)))
(.right true 23203125000000000000000000
(.stop 255 t07224 t07029)
(.stop 95 t07224 t07030)))
(.right true 6875000000000000000000000
(.left true 717074871063232421875000000
(.left false 484375000000000000000000000
(.stop 255 t07225 t07028)
(.stop 255 t07226 t07028))
(.left false 484375000000000000000000000
(.stop 191 t07227 t07028)
(.stop 191 t07228 t07028)))
(.right true 23203125000000000000000000
(.left true 717074871063232421875000000
(.stop 159 t07231 t07029)
(.stop 127 t07232 t07029))
(.stop 127 t07229 t07030)))))))
(.right false 166000000000000000000000000
(.left true 817775726318359375000000000
(.right false 83000000000000000000000000
(.left false 468750000000000000000000000
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 159 t07233 t07002)
(.stop 95 t07234 t07002))
(.stop 127 t07235 t07042))
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 159 t07236 t07002)
(.stop 127 t07237 t07002))
(.stop 127 t07238 t07042)))
(.left false 468750000000000000000000000
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 159 t07233 t07009)
(.stop 127 t07234 t07009))
(.stop 127 t07235 t07043))
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 159 t07236 t07009)
(.stop 127 t07237 t07009))
(.right true 23203125000000000000000000
(.stop 127 t07238 t07010)
(.stop 95 t07238 t07011)))))
(.left false 468750000000000000000000000
(.right false 83000000000000000000000000
(.stop 95 t07239 t07034)
(.stop 95 t07239 t07036))
(.right false 83000000000000000000000000
(.stop 127 t07240 t07034)
(.stop 127 t07240 t07036))))
(.left true 817775726318359375000000000
(.right false 249000000000000000000000000
(.left false 468750000000000000000000000
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 159 t07233 t07023)
(.stop 127 t07234 t07023))
(.stop 159 t07235 t07027))
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 159 t07236 t07023)
(.stop 127 t07237 t07023))
(.right true 23203125000000000000000000
(.stop 127 t07238 t07024)
(.stop 95 t07238 t07025))))
(.left false 468750000000000000000000000
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 159 t07233 t07028)
(.stop 95 t07234 t07028))
(.stop 159 t07235 t07032))
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 159 t07236 t07028)
(.stop 127 t07237 t07028))
(.stop 191 t07238 t07032))))
(.right false 249000000000000000000000000
(.left false 468750000000000000000000000
(.stop 95 t07239 t07026)
(.stop 127 t07240 t07026))
(.left false 468750000000000000000000000
(.stop 95 t07239 t07031)
(.stop 127 t07240 t07031)))))))
(.left true 1046600341796875000000000000
(.left false 437500000000000000000000000
(.right false 166000000000000000000000000
(.stop 95 t07241 t07039)
(.stop 95 t07241 t07058))
(.right false 166000000000000000000000000
(.left true 966129302978515625000000000
(.stop 95 t07242 t07039)
(.stop 63 t07243 t07039))
(.left true 966129302978515625000000000
(.stop 95 t07242 t07058)
(.stop 63 t07243 t07058))))
(.stop 95 t07244 t07157))))
(.left false 375000000000000000000000000
(.left true 1624755859375000000000000000
(.stop 47 t07245 t07157)
(.stop 31 t07246 t07157))
(.left true 1624755859375000000000000000
(.stop 47 t07247 t07157)
(.stop 31 t07248 t07157)))))
(.left false 250000000000000000000000000
(.left true 3349609375000000000000000000
(.left true 2681884765625000000000000000
(.stop 23 t07249 t07157)
(.stop 23 t07250 t07157))
(.left true 4119873046875000000000000000
(.stop 23 t07251 t07157)
(.stop 15 t07252 t07157)))
(.left true 3349609375000000000000000000
(.left true 2681884765625000000000000000
(.stop 23 t07253 t07157)
(.stop 23 t07254 t07157))
(.left true 4119873046875000000000000000
(.stop 23 t07255 t07157)
(.stop 15 t07256 t07157))))))
(.left false 750000000000000000000000000
(.left true 625000000000000000000000000
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07257 t07002)
(.right true 23203125000000000000000000
(.stop 127 t07257 t07006)
(.stop 127 t07257 t07007)))
(.right true 6875000000000000000000000
(.stop 95 t07257 t07009)
(.right true 23203125000000000000000000
(.right false 124500000000000000000000000
(.stop 127 t07257 t07082)
(.stop 127 t07257 t07083))
(.right false 124500000000000000000000000
(.stop 127 t07257 t07019)
(.stop 127 t07257 t07020)))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07257 t07023)
(.right true 23203125000000000000000000
(.stop 127 t07257 t07024)
(.right false 207500000000000000000000000
(.stop 127 t07257 t07084)
(.stop 127 t07257 t07085))))
(.right true 6875000000000000000000000
(.stop 95 t07257 t07028)
(.right true 23203125000000000000000000
(.stop 127 t07257 t07029)
(.left true 9765625000000000000000000
(.stop 95 t07258 t07030)
(.left false 625000000000000000000000000
(.stop 127 t07259 t07030)
(.stop 127 t07260 t07030)))))))
(.left true 263671875000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 625000000000000000000000000
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t07261 t07002)
(.stop 127 t07262 t07002))
(.left true 152587890625000000000000000
(.right true 23203125000000000000000000
(.stop 95 t07261 t07006)
(.stop 95 t07261 t07007))
(.right true 23203125000000000000000000
(.stop 127 t07262 t07006)
(.stop 127 t07262 t07007))))
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t07263 t07002)
(.stop 127 t07264 t07002))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t07263 t07006)
(.stop 127 t07264 t07006))
(.left true 152587890625000000000000000
(.stop 95 t07263 t07007)
(.stop 127 t07264 t07007)))))
(.left false 625000000000000000000000000
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t07261 t07009)
(.stop 127 t07262 t07009))
(.left true 152587890625000000000000000
(.right true 23203125000000000000000000
(.stop 95 t07261 t07010)
(.stop 127 t07261 t07011))
(.right true 23203125000000000000000000
(.right false 124500000000000000000000000
(.stop 127 t07262 t07082)
(.stop 127 t07262 t07083))
(.right false 124500000000000000000000000
(.stop 127 t07262 t07019)
(.stop 159 t07262 t07020)))))
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t07263 t07009)
(.stop 127 t07264 t07009))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t07263 t07010)
(.stop 127 t07264 t07010))
(.left true 152587890625000000000000000
(.stop 127 t07263 t07011)
(.right false 124500000000000000000000000
(.stop 127 t07264 t07019)
(.stop 127 t07264 t07020)))))))
(.right false 249000000000000000000000000
(.left false 625000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07261 t07023)
(.right true 23203125000000000000000000
(.stop 95 t07261 t07024)
(.stop 127 t07261 t07025)))
(.right true 6875000000000000000000000
(.stop 127 t07262 t07023)
(.right true 23203125000000000000000000
(.stop 127 t07262 t07024)
(.left true 203094482421875000000000000
(.stop 127 t07265 t07025)
(.stop 127 t07266 t07025)))))
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t07263 t07023)
(.stop 127 t07264 t07023))
(.left true 152587890625000000000000000
(.right true 23203125000000000000000000
(.stop 95 t07263 t07024)
(.stop 127 t07263 t07025))
(.right true 23203125000000000000000000
(.stop 127 t07264 t07024)
(.right false 207500000000000000000000000
(.stop 127 t07264 t07084)
(.stop 127 t07264 t07085))))))
(.left false 625000000000000000000000000
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07261 t07028)
(.right true 23203125000000000000000000
(.stop 95 t07261 t07029)
(.stop 127 t07261 t07030)))
(.right true 6875000000000000000000000
(.stop 127 t07262 t07028)
(.left true 203094482421875000000000000
(.stop 127 t07265 t07032)
(.right true 23203125000000000000000000
(.stop 127 t07266 t07029)
(.stop 127 t07266 t07030)))))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07263 t07028)
(.right true 23203125000000000000000000
(.stop 95 t07263 t07029)
(.stop 127 t07263 t07030)))
(.right true 6875000000000000000000000
(.stop 127 t07264 t07028)
(.right true 23203125000000000000000000
(.stop 127 t07264 t07029)
(.stop 159 t07264 t07030)))))))
(.left false 625000000000000000000000000
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 335235595703125000000000000
(.stop 127 t07267 t07002)
(.left false 562500000000000000000000000
(.stop 127 t07268 t07002)
(.stop 127 t07269 t07002)))
(.left true 335235595703125000000000000
(.right true 23203125000000000000000000
(.stop 127 t07267 t07006)
(.stop 127 t07267 t07007))
(.right true 23203125000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t07268 t07006)
(.stop 127 t07269 t07006))
(.left false 562500000000000000000000000
(.stop 127 t07268 t07007)
(.stop 127 t07269 t07007)))))
(.right true 6875000000000000000000000
(.left true 335235595703125000000000000
(.stop 127 t07267 t07009)
(.left false 562500000000000000000000000
(.stop 127 t07268 t07009)
(.stop 127 t07269 t07009)))
(.right true 23203125000000000000000000
(.left true 335235595703125000000000000
(.stop 127 t07267 t07010)
(.left false 562500000000000000000000000
(.stop 127 t07268 t07010)
(.stop 127 t07269 t07010)))
(.left true 335235595703125000000000000
(.right false 124500000000000000000000000
(.stop 127 t07267 t07019)
(.stop 127 t07267 t07020))
(.left false 562500000000000000000000000
(.stop 159 t07268 t07011)
(.stop 127 t07269 t07011))))))
(.right false 249000000000000000000000000
(.left true 335235595703125000000000000
(.right true 6875000000000000000000000
(.stop 127 t07267 t07023)
(.right true 23203125000000000000000000
(.stop 127 t07267 t07024)
(.left false 562500000000000000000000000
(.stop 127 t07270 t07025)
(.stop 127 t07271 t07025))))
(.right true 6875000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t07268 t07023)
(.stop 127 t07269 t07023))
(.left false 562500000000000000000000000
(.right true 23203125000000000000000000
(.stop 127 t07268 t07024)
(.stop 159 t07268 t07025))
(.right true 23203125000000000000000000
(.stop 127 t07269 t07024)
(.stop 159 t07269 t07025)))))
(.left true 335235595703125000000000000
(.right true 6875000000000000000000000
(.stop 127 t07267 t07028)
(.left false 562500000000000000000000000
(.stop 159 t07270 t07032)
(.stop 159 t07271 t07032)))
(.left false 562500000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t07268 t07028)
(.right true 23203125000000000000000000
(.stop 127 t07268 t07029)
(.stop 159 t07268 t07030)))
(.right true 6875000000000000000000000
(.stop 127 t07269 t07028)
(.right true 23203125000000000000000000
(.stop 127 t07269 t07029)
(.stop 159 t07269 t07030)))))))
(.right false 166000000000000000000000000
(.left true 514984130859375000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left false 562500000000000000000000000
(.stop 191 t07272 t07002)
(.stop 191 t07273 t07002))
(.left false 562500000000000000000000000
(.right true 23203125000000000000000000
(.stop 159 t07272 t07006)
(.stop 127 t07272 t07007))
(.right true 23203125000000000000000000
(.stop 159 t07273 t07006)
(.stop 127 t07273 t07007))))
(.right true 6875000000000000000000000
(.left false 562500000000000000000000000
(.stop 191 t07272 t07009)
(.stop 191 t07273 t07009))
(.left false 562500000000000000000000000
(.right true 23203125000000000000000000
(.left true 465183258056640625000000000
(.stop 127 t07274 t07010)
(.stop 127 t07275 t07010))
(.right false 124500000000000000000000000
(.stop 159 t07272 t07019)
(.stop 159 t07272 t07020)))
(.right true 23203125000000000000000000
(.right false 124500000000000000000000000
(.stop 159 t07273 t07082)
(.stop 159 t07273 t07083))
(.right false 124500000000000000000000000
(.stop 159 t07273 t07019)
(.stop 159 t07273 t07020))))))
(.left false 562500000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t07276 t07002)
(.left false 531250000000000000000000000
(.stop 191 t07277 t07002)
(.stop 191 t07278 t07002)))
(.right true 23203125000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t07276 t07006)
(.left false 531250000000000000000000000
(.stop 159 t07277 t07006)
(.stop 159 t07278 t07006)))
(.left true 568218231201171875000000000
(.stop 127 t07276 t07007)
(.stop 127 t07279 t07007))))
(.right true 6875000000000000000000000
(.left true 568218231201171875000000000
(.stop 191 t07276 t07009)
(.left false 531250000000000000000000000
(.stop 191 t07277 t07009)
(.stop 191 t07278 t07009)))
(.right true 23203125000000000000000000
(.left true 568218231201171875000000000
(.stop 191 t07276 t07010)
(.left false 531250000000000000000000000
(.stop 191 t07277 t07010)
(.stop 159 t07278 t07010)))
(.left true 568218231201171875000000000
(.stop 191 t07276 t07011)
(.right false 124500000000000000000000000
(.stop 127 t07279 t07019)
(.stop 159 t07279 t07020))))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t07280 t07002)
(.left false 593750000000000000000000000
(.stop 191 t07281 t07002)
(.stop 159 t07282 t07002)))
(.right true 23203125000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t07280 t07006)
(.left false 593750000000000000000000000
(.stop 159 t07281 t07006)
(.stop 159 t07282 t07006)))
(.left true 568218231201171875000000000
(.stop 127 t07280 t07007)
(.stop 127 t07283 t07007))))
(.right true 6875000000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t07280 t07009)
(.left false 593750000000000000000000000
(.stop 191 t07281 t07009)
(.stop 159 t07282 t07009)))
(.right true 23203125000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t07280 t07010)
(.right false 124500000000000000000000000
(.stop 255 t07283 t07082)
(.stop 255 t07283 t07083)))
(.right false 124500000000000000000000000
(.left true 568218231201171875000000000
(.stop 127 t07280 t07019)
(.stop 127 t07283 t07019))
(.left true 568218231201171875000000000
(.stop 127 t07280 t07020)
(.stop 159 t07283 t07020))))))))
(.left true 514984130859375000000000000
(.right false 249000000000000000000000000
(.left false 562500000000000000000000000
(.right true 6875000000000000000000000
(.stop 191 t07272 t07023)
(.right true 23203125000000000000000000
(.stop 255 t07272 t07024)
(.left true 465183258056640625000000000
(.stop 127 t07274 t07025)
(.stop 159 t07275 t07025))))
(.right true 6875000000000000000000000
(.stop 191 t07273 t07023)
(.right true 23203125000000000000000000
(.stop 191 t07273 t07024)
(.left true 465183258056640625000000000
(.stop 127 t07284 t07025)
(.stop 159 t07285 t07025)))))
(.left false 562500000000000000000000000
(.right true 6875000000000000000000000
(.stop 191 t07272 t07028)
(.left true 465183258056640625000000000
(.stop 191 t07274 t07032)
(.right true 23203125000000000000000000
(.stop 159 t07275 t07029)
(.stop 159 t07275 t07030))))
(.right true 6875000000000000000000000
(.stop 191 t07273 t07028)
(.right true 23203125000000000000000000
(.stop 191 t07273 t07029)
(.left true 465183258056640625000000000
(.stop 127 t07284 t07030)
(.stop 159 t07285 t07030))))))
(.right false 249000000000000000000000000
(.left false 562500000000000000000000000
(.right true 6875000000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t07276 t07023)
(.left false 531250000000000000000000000
(.stop 191 t07277 t07023)
(.stop 191 t07278 t07023)))
(.left true 568218231201171875000000000
(.right true 23203125000000000000000000
(.stop 191 t07276 t07024)
(.stop 191 t07276 t07025))
(.right true 23203125000000000000000000
(.left false 531250000000000000000000000
(.stop 191 t07277 t07024)
(.stop 159 t07278 t07024))
(.left false 531250000000000000000000000
(.stop 159 t07277 t07025)
(.stop 159 t07278 t07025)))))
(.right true 6875000000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t07280 t07023)
(.left false 593750000000000000000000000
(.stop 191 t07281 t07023)
(.stop 159 t07282 t07023)))
(.right true 23203125000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t07280 t07024)
(.left false 593750000000000000000000000
(.stop 159 t07281 t07024)
(.stop 159 t07282 t07024)))
(.left true 568218231201171875000000000
(.stop 159 t07280 t07025)
(.right false 207500000000000000000000000
(.stop 159 t07283 t07084)
(.stop 159 t07283 t07085))))))
(.left false 562500000000000000000000000
(.left true 568218231201171875000000000
(.right true 6875000000000000000000000
(.stop 159 t07276 t07028)
(.right true 23203125000000000000000000
(.stop 191 t07276 t07029)
(.stop 191 t07276 t07030)))
(.right true 6875000000000000000000000
(.left false 531250000000000000000000000
(.stop 191 t07277 t07028)
(.stop 191 t07278 t07028))
(.left false 531250000000000000000000000
(.right true 23203125000000000000000000
(.stop 191 t07277 t07029)
(.stop 159 t07277 t07030))
(.right true 23203125000000000000000000
(.stop 159 t07278 t07029)
(.stop 159 t07278 t07030)))))
(.right true 6875000000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t07280 t07028)
(.stop 359 t07283 t07028))
(.left true 568218231201171875000000000
(.right true 23203125000000000000000000
(.stop 159 t07280 t07029)
(.stop 159 t07280 t07030))
(.right true 23203125000000000000000000
(.stop 319 t07283 t07029)
(.stop 255 t07283 t07030)))))))))
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 335235595703125000000000000
(.stop 127 t07286 t07002)
(.stop 159 t07287 t07002))
(.right true 23203125000000000000000000
(.left true 335235595703125000000000000
(.stop 127 t07286 t07006)
(.stop 159 t07287 t07006))
(.left true 335235595703125000000000000
(.stop 127 t07286 t07007)
(.stop 159 t07287 t07007))))
(.right true 6875000000000000000000000
(.left true 335235595703125000000000000
(.stop 127 t07286 t07009)
(.stop 159 t07287 t07009))
(.right true 23203125000000000000000000
(.left true 335235595703125000000000000
(.stop 127 t07286 t07010)
(.right false 124500000000000000000000000
(.stop 159 t07287 t07082)
(.stop 159 t07287 t07083)))
(.right false 124500000000000000000000000
(.left true 335235595703125000000000000
(.stop 127 t07286 t07019)
(.stop 159 t07287 t07019))
(.left true 335235595703125000000000000
(.stop 127 t07286 t07020)
(.stop 159 t07287 t07020))))))
(.right false 83000000000000000000000000
(.left true 514984130859375000000000000
(.right true 6875000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t07288 t07002)
(.stop 159 t07289 t07002))
(.right true 23203125000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t07288 t07006)
(.stop 159 t07289 t07006))
(.left false 687500000000000000000000000
(.stop 127 t07288 t07007)
(.stop 127 t07289 t07007))))
(.right true 6875000000000000000000000
(.left false 687500000000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t07290 t07002)
(.stop 255 t07291 t07002))
(.left true 568218231201171875000000000
(.stop 159 t07292 t07002)
(.stop 191 t07293 t07002)))
(.left false 687500000000000000000000000
(.right true 23203125000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t07290 t07006)
(.stop 191 t07291 t07006))
(.left true 568218231201171875000000000
(.stop 127 t07290 t07007)
(.stop 127 t07291 t07007)))
(.right true 23203125000000000000000000
(.left true 568218231201171875000000000
(.stop 127 t07292 t07006)
(.stop 159 t07293 t07006))
(.stop 191 t07294 t07007)))))
(.left true 514984130859375000000000000
(.right true 6875000000000000000000000
(.left false 687500000000000000000000000
(.stop 191 t07288 t07009)
(.stop 159 t07289 t07009))
(.right true 23203125000000000000000000
(.left false 687500000000000000000000000
(.right false 124500000000000000000000000
(.stop 159 t07288 t07082)
(.stop 159 t07288 t07083))
(.stop 159 t07289 t07010))
(.right false 124500000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t07288 t07019)
(.stop 127 t07289 t07019))
(.left false 687500000000000000000000000
(.stop 159 t07288 t07020)
(.stop 127 t07289 t07020)))))
(.right true 6875000000000000000000000
(.left false 687500000000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t07290 t07009)
(.stop 255 t07291 t07009))
(.left true 568218231201171875000000000
(.stop 159 t07292 t07009)
(.stop 191 t07293 t07009)))
(.right true 23203125000000000000000000
(.left false 687500000000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t07290 t07010)
(.right false 124500000000000000000000000
(.stop 191 t07291 t07082)
(.stop 191 t07291 t07083)))
(.right false 124500000000000000000000000
(.left true 568218231201171875000000000
(.stop 127 t07292 t07082)
(.stop 159 t07293 t07082))
(.left true 568218231201171875000000000
(.stop 127 t07292 t07083)
(.stop 159 t07293 t07083))))
(.left false 687500000000000000000000000
(.right false 124500000000000000000000000
(.left true 568218231201171875000000000
(.stop 127 t07290 t07019)
(.stop 127 t07291 t07019))
(.left true 568218231201171875000000000
(.stop 127 t07290 t07020)
(.stop 127 t07291 t07020)))
(.right false 124500000000000000000000000
(.stop 159 t07294 t07019)
(.stop 191 t07294 t07020))))))))
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 335235595703125000000000000
(.stop 127 t07286 t07023)
(.stop 159 t07287 t07023))
(.right true 23203125000000000000000000
(.left true 335235595703125000000000000
(.stop 127 t07286 t07024)
(.stop 159 t07287 t07024))
(.left true 335235595703125000000000000
(.stop 159 t07286 t07025)
(.left false 687500000000000000000000000
(.stop 159 t07295 t07025)
(.stop 127 t07296 t07025)))))
(.left true 335235595703125000000000000
(.right true 6875000000000000000000000
(.stop 127 t07286 t07028)
(.right true 23203125000000000000000000
(.stop 127 t07286 t07029)
(.stop 127 t07286 t07030)))
(.right true 6875000000000000000000000
(.stop 159 t07287 t07028)
(.right true 23203125000000000000000000
(.stop 159 t07287 t07029)
(.left false 687500000000000000000000000
(.stop 127 t07295 t07030)
(.stop 127 t07296 t07030))))))
(.right false 249000000000000000000000000
(.left true 514984130859375000000000000
(.right true 6875000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t07288 t07023)
(.stop 159 t07289 t07023))
(.right true 23203125000000000000000000
(.left false 687500000000000000000000000
(.stop 191 t07288 t07024)
(.stop 159 t07289 t07024))
(.left false 687500000000000000000000000
(.right false 207500000000000000000000000
(.stop 159 t07288 t07084)
(.stop 159 t07288 t07085))
(.right false 207500000000000000000000000
(.stop 127 t07289 t07084)
(.stop 159 t07289 t07085)))))
(.left false 687500000000000000000000000
(.right true 6875000000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t07290 t07023)
(.stop 255 t07291 t07023))
(.right true 23203125000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t07290 t07024)
(.stop 191 t07291 t07024))
(.left true 568218231201171875000000000
(.stop 159 t07290 t07025)
(.stop 191 t07291 t07025))))
(.right true 6875000000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t07292 t07023)
(.stop 191 t07293 t07023))
(.right true 23203125000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t07292 t07024)
(.stop 191 t07293 t07024))
(.left true 568218231201171875000000000
(.stop 127 t07292 t07025)
(.stop 159 t07293 t07025))))))
(.left true 514984130859375000000000000
(.left false 687500000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t07288 t07028)
(.right true 23203125000000000000000000
(.stop 191 t07288 t07029)
(.stop 255 t07288 t07030)))
(.right true 6875000000000000000000000
(.stop 159 t07289 t07028)
(.right true 23203125000000000000000000
(.stop 159 t07289 t07029)
(.stop 159 t07289 t07030))))
(.left false 687500000000000000000000000
(.right true 6875000000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t07290 t07028)
(.stop 191 t07291 t07028))
(.left true 568218231201171875000000000
(.right true 23203125000000000000000000
(.stop 159 t07290 t07029)
(.stop 159 t07290 t07030))
(.right true 23203125000000000000000000
(.stop 191 t07291 t07029)
(.stop 191 t07291 t07030))))
(.right true 6875000000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t07292 t07028)
(.stop 191 t07293 t07028))
(.right true 23203125000000000000000000
(.left true 568218231201171875000000000
(.stop 159 t07292 t07029)
(.stop 159 t07293 t07029))
(.left true 568218231201171875000000000
(.stop 127 t07292 t07030)
(.stop 159 t07293 t07030))))))))))))
(.left true 2109375000000000000000000000
(.left true 1220703125000000000000000000
(.left false 625000000000000000000000000
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.left true 749664306640625000000000000
(.left false 562500000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.left false 531250000000000000000000000
(.left true 654757022857666015625000000
(.stop 255 t07297 t07002)
(.left false 515625000000000000000000000
(.stop 255 t07298 t07002)
(.stop 191 t07299 t07002)))
(.left true 654757022857666015625000000
(.stop 191 t07300 t07002)
(.stop 319 t07301 t07002)))
(.left false 531250000000000000000000000
(.left true 717074871063232421875000000
(.left false 515625000000000000000000000
(.stop 255 t07302 t07002)
(.stop 255 t07303 t07002))
(.left false 515625000000000000000000000
(.stop 255 t07304 t07002)
(.stop 191 t07305 t07002)))
(.left true 717074871063232421875000000
(.left false 546875000000000000000000000
(.stop 255 t07306 t07002)
(.stop 191 t07307 t07002))
(.left false 546875000000000000000000000
(.stop 191 t07308 t07002)
(.stop 191 t07309 t07002)))))
(.left true 685443878173828125000000000
(.right true 23203125000000000000000000
(.left false 531250000000000000000000000
(.stop 191 t07310 t07006)
(.stop 191 t07311 t07006))
(.stop 127 t07312 t07007))
(.left false 531250000000000000000000000
(.right true 23203125000000000000000000
(.stop 159 t07313 t07006)
(.stop 95 t07313 t07007))
(.right true 23203125000000000000000000
(.stop 159 t07314 t07006)
(.stop 95 t07314 t07007)))))
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.left false 531250000000000000000000000
(.left true 654757022857666015625000000
(.stop 255 t07297 t07009)
(.left false 515625000000000000000000000
(.stop 255 t07298 t07009)
(.stop 255 t07299 t07009)))
(.left true 654757022857666015625000000
(.stop 191 t07300 t07009)
(.stop 319 t07301 t07009)))
(.left false 531250000000000000000000000
(.left true 717074871063232421875000000
(.left false 515625000000000000000000000
(.stop 255 t07302 t07009)
(.stop 255 t07303 t07009))
(.left false 515625000000000000000000000
(.stop 255 t07304 t07009)
(.stop 191 t07305 t07009)))
(.left true 717074871063232421875000000
(.left false 546875000000000000000000000
(.stop 255 t07306 t07009)
(.stop 191 t07307 t07009))
(.left false 546875000000000000000000000
(.stop 191 t07308 t07009)
(.stop 191 t07309 t07009)))))
(.left true 685443878173828125000000000
(.right true 23203125000000000000000000
(.left false 531250000000000000000000000
(.left true 654757022857666015625000000
(.stop 159 t07297 t07010)
(.stop 159 t07315 t07010))
(.right false 124500000000000000000000000
(.stop 191 t07311 t07082)
(.stop 191 t07311 t07083)))
(.stop 319 t07312 t07011))
(.right true 23203125000000000000000000
(.left false 531250000000000000000000000
(.stop 319 t07313 t07010)
(.stop 255 t07314 t07010))
(.stop 127 t07316 t07011)))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.left false 593750000000000000000000000
(.left true 654757022857666015625000000
(.stop 191 t07317 t07002)
(.stop 255 t07318 t07002))
(.stop 255 t07319 t07002))
(.left false 593750000000000000000000000
(.left true 717074871063232421875000000
(.stop 255 t07320 t07002)
(.stop 255 t07321 t07002))
(.left true 717074871063232421875000000
(.stop 191 t07322 t07002)
(.stop 191 t07323 t07002))))
(.left true 685443878173828125000000000
(.right true 23203125000000000000000000
(.left false 593750000000000000000000000
(.stop 191 t07324 t07006)
(.stop 159 t07319 t07006))
(.stop 127 t07325 t07007))
(.right true 23203125000000000000000000
(.left false 593750000000000000000000000
(.stop 159 t07326 t07006)
(.stop 159 t07327 t07006))
(.stop 127 t07328 t07007))))
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.left false 593750000000000000000000000
(.left true 654757022857666015625000000
(.stop 191 t07317 t07009)
(.stop 255 t07318 t07009))
(.stop 255 t07319 t07009))
(.left false 593750000000000000000000000
(.left true 717074871063232421875000000
(.stop 255 t07320 t07009)
(.stop 255 t07321 t07009))
(.stop 319 t07327 t07009)))
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.left false 593750000000000000000000000
(.right false 124500000000000000000000000
(.stop 159 t07324 t07082)
(.stop 191 t07324 t07083))
(.stop 255 t07319 t07010))
(.left false 593750000000000000000000000
(.stop 191 t07326 t07010)
(.stop 159 t07327 t07010)))
(.left true 685443878173828125000000000
(.right false 124500000000000000000000000
(.stop 127 t07325 t07019)
(.stop 159 t07325 t07020))
(.stop 159 t07328 t07011))))))
(.left false 562500000000000000000000000
(.left true 817775726318359375000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left false 531250000000000000000000000
(.left true 783226490020751953125000000
(.stop 191 t07329 t07002)
(.stop 127 t07330 t07002))
(.left true 783226490020751953125000000
(.stop 191 t07331 t07002)
(.stop 127 t07332 t07002)))
(.left false 531250000000000000000000000
(.right true 23203125000000000000000000
(.stop 127 t07333 t07006)
(.stop 95 t07333 t07007))
(.right true 23203125000000000000000000
(.stop 127 t07334 t07006)
(.stop 95 t07334 t07007))))
(.right true 6875000000000000000000000
(.left false 531250000000000000000000000
(.left true 783226490020751953125000000
(.stop 191 t07329 t07009)
(.stop 127 t07330 t07009))
(.left true 783226490020751953125000000
(.stop 191 t07331 t07009)
(.stop 127 t07332 t07009)))
(.left false 531250000000000000000000000
(.right true 23203125000000000000000000
(.stop 127 t07333 t07010)
(.stop 95 t07333 t07011))
(.right true 23203125000000000000000000
(.stop 127 t07334 t07010)
(.stop 95 t07334 t07011)))))
(.right false 83000000000000000000000000
(.left false 531250000000000000000000000
(.stop 159 t07335 t07034)
(.right true 6875000000000000000000000
(.stop 127 t07336 t07002)
(.stop 95 t07336 t07042)))
(.left false 531250000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t07335 t07009)
(.stop 95 t07335 t07043))
(.right true 6875000000000000000000000
(.stop 127 t07336 t07009)
(.stop 95 t07336 t07043)))))
(.right false 83000000000000000000000000
(.left true 817775726318359375000000000
(.right true 6875000000000000000000000
(.left false 593750000000000000000000000
(.left true 783226490020751953125000000
(.stop 191 t07337 t07002)
(.stop 159 t07338 t07002))
(.stop 255 t07339 t07002))
(.right true 23203125000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t07340 t07006)
(.stop 127 t07339 t07006))
(.stop 95 t07341 t07007)))
(.right true 6875000000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t07342 t07002)
(.stop 127 t07343 t07002))
(.stop 191 t07344 t07042)))
(.left true 817775726318359375000000000
(.right true 6875000000000000000000000
(.left false 593750000000000000000000000
(.left true 783226490020751953125000000
(.stop 191 t07337 t07009)
(.stop 159 t07338 t07009))
(.stop 255 t07339 t07009))
(.right true 23203125000000000000000000
(.left false 593750000000000000000000000
(.stop 159 t07340 t07010)
(.stop 159 t07339 t07010))
(.stop 127 t07341 t07011)))
(.right true 6875000000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t07342 t07009)
(.stop 127 t07343 t07009))
(.left false 593750000000000000000000000
(.stop 127 t07342 t07043)
(.stop 127 t07343 t07043)))))))
(.left true 749664306640625000000000000
(.left false 562500000000000000000000000
(.right false 249000000000000000000000000
(.left true 685443878173828125000000000
(.right true 6875000000000000000000000
(.left false 531250000000000000000000000
(.left true 654757022857666015625000000
(.stop 191 t07297 t07023)
(.left false 515625000000000000000000000
(.stop 255 t07298 t07023)
(.stop 191 t07299 t07023)))
(.left true 654757022857666015625000000
(.stop 191 t07300 t07023)
(.stop 255 t07301 t07023)))
(.right true 23203125000000000000000000
(.left false 531250000000000000000000000
(.left true 654757022857666015625000000
(.stop 159 t07297 t07024)
(.stop 159 t07315 t07024))
(.stop 319 t07311 t07024))
(.left false 531250000000000000000000000
(.stop 127 t07310 t07025)
(.stop 127 t07311 t07025))))
(.right true 6875000000000000000000000
(.left false 531250000000000000000000000
(.left true 717074871063232421875000000
(.left false 515625000000000000000000000
(.stop 255 t07302 t07023)
(.stop 255 t07303 t07023))
(.left false 515625000000000000000000000
(.stop 255 t07304 t07023)
(.stop 191 t07305 t07023)))
(.left true 717074871063232421875000000
(.stop 319 t07345 t07023)
(.stop 319 t07346 t07023)))
(.left false 531250000000000000000000000
(.right true 23203125000000000000000000
(.stop 255 t07313 t07024)
(.stop 127 t07313 t07025))
(.right true 23203125000000000000000000
(.stop 191 t07314 t07024)
(.stop 127 t07314 t07025)))))
(.left true 685443878173828125000000000
(.right true 6875000000000000000000000
(.left false 531250000000000000000000000
(.left true 654757022857666015625000000
(.stop 191 t07297 t07028)
(.left false 515625000000000000000000000
(.stop 255 t07298 t07028)
(.stop 191 t07299 t07028)))
(.left true 654757022857666015625000000
(.stop 191 t07300 t07028)
(.stop 255 t07301 t07028)))
(.left false 531250000000000000000000000
(.right true 23203125000000000000000000
(.left true 654757022857666015625000000
(.stop 159 t07297 t07029)
(.stop 159 t07315 t07029))
(.stop 127 t07310 t07030))
(.right true 23203125000000000000000000
(.stop 255 t07311 t07029)
(.stop 159 t07311 t07030))))
(.left false 531250000000000000000000000
(.right true 6875000000000000000000000
(.left true 717074871063232421875000000
(.left false 515625000000000000000000000
(.stop 255 t07302 t07028)
(.stop 255 t07303 t07028))
(.left false 515625000000000000000000000
(.stop 191 t07304 t07028)
(.stop 191 t07305 t07028)))
(.right true 23203125000000000000000000
(.stop 255 t07313 t07029)
(.stop 127 t07313 t07030)))
(.right true 6875000000000000000000000
(.left true 717074871063232421875000000
(.stop 319 t07345 t07028)
(.stop 255 t07346 t07028))
(.right true 23203125000000000000000000
(.stop 191 t07314 t07029)
(.stop 127 t07314 t07030))))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.left false 593750000000000000000000000
(.left true 654757022857666015625000000
(.stop 159 t07317 t07023)
(.stop 191 t07318 t07023))
(.stop 255 t07319 t07023))
(.left false 593750000000000000000000000
(.left true 717074871063232421875000000
(.stop 255 t07320 t07023)
(.stop 191 t07321 t07023))
(.stop 255 t07327 t07023)))
(.left true 685443878173828125000000000
(.right true 23203125000000000000000000
(.left false 593750000000000000000000000
(.stop 255 t07324 t07024)
(.stop 191 t07319 t07024))
(.left false 593750000000000000000000000
(.stop 127 t07324 t07025)
(.stop 127 t07319 t07025)))
(.right true 23203125000000000000000000
(.left false 593750000000000000000000000
(.stop 191 t07326 t07024)
(.stop 159 t07327 t07024))
(.stop 191 t07328 t07025))))
(.left true 685443878173828125000000000
(.right true 6875000000000000000000000
(.left false 593750000000000000000000000
(.stop 319 t07324 t07028)
(.stop 255 t07319 t07028))
(.right true 23203125000000000000000000
(.left false 593750000000000000000000000
(.stop 255 t07324 t07029)
(.stop 191 t07319 t07029))
(.stop 255 t07325 t07030)))
(.right true 6875000000000000000000000
(.left false 593750000000000000000000000
(.left true 717074871063232421875000000
(.stop 255 t07320 t07028)
(.stop 191 t07321 t07028))
(.stop 255 t07327 t07028))
(.left false 593750000000000000000000000
(.right true 23203125000000000000000000
(.stop 191 t07326 t07029)
(.stop 127 t07326 t07030))
(.right true 23203125000000000000000000
(.stop 159 t07327 t07029)
(.stop 127 t07327 t07030)))))))
(.left false 562500000000000000000000000
(.right false 249000000000000000000000000
(.left true 817775726318359375000000000
(.left false 531250000000000000000000000
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 191 t07329 t07023)
(.stop 127 t07330 t07023))
(.right true 23203125000000000000000000
(.stop 127 t07333 t07024)
(.stop 95 t07333 t07025)))
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 191 t07331 t07023)
(.stop 127 t07332 t07023))
(.right true 23203125000000000000000000
(.stop 159 t07334 t07024)
(.stop 95 t07334 t07025))))
(.left false 531250000000000000000000000
(.stop 159 t07335 t07026)
(.right true 6875000000000000000000000
(.stop 127 t07336 t07023)
(.stop 95 t07336 t07027))))
(.left true 817775726318359375000000000
(.left false 531250000000000000000000000
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 191 t07329 t07028)
(.stop 127 t07330 t07028))
(.right true 23203125000000000000000000
(.stop 127 t07333 t07029)
(.stop 95 t07333 t07030)))
(.right true 6875000000000000000000000
(.left true 783226490020751953125000000
(.stop 191 t07331 t07028)
(.stop 127 t07332 t07028))
(.right true 23203125000000000000000000
(.stop 159 t07334 t07029)
(.stop 95 t07334 t07030))))
(.left false 531250000000000000000000000
(.stop 127 t07335 t07031)
(.stop 159 t07336 t07031))))
(.right false 249000000000000000000000000
(.left true 817775726318359375000000000
(.right true 6875000000000000000000000
(.left false 593750000000000000000000000
(.left true 783226490020751953125000000
(.stop 191 t07337 t07023)
(.stop 159 t07338 t07023))
(.stop 255 t07339 t07023))
(.left false 593750000000000000000000000
(.right true 23203125000000000000000000
(.stop 159 t07340 t07024)
(.stop 95 t07340 t07025))
(.right true 23203125000000000000000000
(.stop 159 t07339 t07024)
(.stop 95 t07339 t07025))))
(.left false 593750000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t07342 t07023)
(.stop 127 t07342 t07027))
(.right true 6875000000000000000000000
(.stop 127 t07343 t07023)
(.stop 127 t07343 t07027))))
(.left true 817775726318359375000000000
(.left false 593750000000000000000000000
(.right true 6875000000000000000000000
(.stop 319 t07340 t07028)
(.right true 23203125000000000000000000
(.stop 159 t07340 t07029)
(.stop 95 t07340 t07030)))
(.right true 6875000000000000000000000
(.stop 255 t07339 t07028)
(.stop 255 t07339 t07032)))
(.left false 593750000000000000000000000
(.stop 191 t07342 t07031)
(.stop 191 t07343 t07031)))))))
(.left true 1046600341796875000000000000
(.left false 562500000000000000000000000
(.right false 166000000000000000000000000
(.left true 966129302978515625000000000
(.stop 95 t07347 t07039)
(.stop 63 t07348 t07039))
(.left true 966129302978515625000000000
(.stop 127 t07347 t07058)
(.stop 63 t07348 t07058)))
(.right false 166000000000000000000000000
(.left true 966129302978515625000000000
(.right false 83000000000000000000000000
(.stop 127 t07349 t07034)
(.stop 127 t07349 t07036))
(.stop 63 t07350 t07039))
(.left true 966129302978515625000000000
(.right false 249000000000000000000000000
(.stop 127 t07349 t07026)
(.stop 127 t07349 t07031))
(.stop 63 t07350 t07058))))
(.left false 562500000000000000000000000
(.stop 63 t07351 t07157)
(.stop 63 t07352 t07157))))
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.left true 749664306640625000000000000
(.right false 83000000000000000000000000
(.left false 687500000000000000000000000
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.left false 656250000000000000000000000
(.stop 191 t07353 t07002)
(.stop 191 t07354 t07002))
(.left false 656250000000000000000000000
(.stop 255 t07355 t07002)
(.stop 191 t07356 t07002)))
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.left false 656250000000000000000000000
(.stop 159 t07353 t07006)
(.stop 159 t07354 t07006))
(.left false 656250000000000000000000000
(.stop 159 t07355 t07006)
(.stop 159 t07356 t07006)))
(.stop 255 t07357 t07007)))
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.stop 255 t07358 t07002)
(.left false 718750000000000000000000000
(.stop 159 t07359 t07002)
(.stop 159 t07360 t07002)))
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.stop 191 t07358 t07006)
(.stop 191 t07361 t07006))
(.stop 159 t07362 t07007))))
(.left false 687500000000000000000000000
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.left false 656250000000000000000000000
(.stop 191 t07353 t07009)
(.stop 191 t07354 t07009))
(.left false 656250000000000000000000000
(.stop 255 t07355 t07009)
(.stop 191 t07356 t07009)))
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.right false 124500000000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t07353 t07082)
(.stop 159 t07354 t07082))
(.stop 255 t07363 t07083))
(.left false 656250000000000000000000000
(.stop 159 t07355 t07010)
(.stop 159 t07356 t07010)))
(.left true 685443878173828125000000000
(.right false 124500000000000000000000000
(.stop 127 t07363 t07019)
(.stop 159 t07363 t07020))
(.stop 159 t07364 t07011))))
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.stop 255 t07358 t07009)
(.left false 718750000000000000000000000
(.stop 159 t07359 t07009)
(.stop 159 t07360 t07009)))
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.right false 124500000000000000000000000
(.stop 191 t07358 t07082)
(.stop 191 t07358 t07083))
(.right false 124500000000000000000000000
(.stop 191 t07361 t07082)
(.stop 191 t07361 t07083)))
(.right false 124500000000000000000000000
(.stop 159 t07362 t07019)
(.stop 159 t07362 t07020))))))
(.left false 687500000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.left false 656250000000000000000000000
(.stop 191 t07365 t07002)
(.stop 159 t07366 t07002))
(.stop 255 t07367 t07002))
(.left true 817775726318359375000000000
(.right true 23203125000000000000000000
(.left false 656250000000000000000000000
(.stop 127 t07365 t07006)
(.stop 127 t07366 t07006))
(.stop 95 t07368 t07007))
(.right true 23203125000000000000000000
(.stop 127 t07367 t07006)
(.stop 95 t07367 t07007))))
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.left false 656250000000000000000000000
(.stop 191 t07365 t07009)
(.stop 159 t07366 t07009))
(.stop 255 t07367 t07009))
(.left true 817775726318359375000000000
(.right true 23203125000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t07365 t07010)
(.stop 127 t07366 t07010))
(.stop 127 t07368 t07011))
(.right true 23203125000000000000000000
(.stop 127 t07367 t07010)
(.stop 95 t07367 t07011)))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.stop 255 t07369 t07002)
(.stop 159 t07370 t07002))
(.left true 817775726318359375000000000
(.right true 23203125000000000000000000
(.stop 159 t07369 t07006)
(.stop 95 t07369 t07007))
(.right true 23203125000000000000000000
(.stop 127 t07370 t07006)
(.stop 95 t07370 t07007))))
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.stop 255 t07369 t07009)
(.stop 159 t07370 t07009))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.stop 191 t07369 t07010)
(.stop 127 t07370 t07010))
(.left true 817775726318359375000000000
(.stop 127 t07369 t07011)
(.stop 95 t07370 t07011)))))))
(.left true 749664306640625000000000000
(.right false 249000000000000000000000000
(.left false 687500000000000000000000000
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.left false 656250000000000000000000000
(.stop 191 t07353 t07023)
(.stop 191 t07354 t07023))
(.left false 656250000000000000000000000
(.stop 255 t07355 t07023)
(.stop 191 t07356 t07023)))
(.left true 685443878173828125000000000
(.right true 23203125000000000000000000
(.left false 656250000000000000000000000
(.stop 191 t07353 t07024)
(.stop 159 t07354 t07024))
(.stop 191 t07363 t07025))
(.right true 23203125000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t07355 t07024)
(.stop 159 t07356 t07024))
(.stop 159 t07364 t07025))))
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.stop 255 t07358 t07023)
(.stop 319 t07361 t07023))
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.stop 191 t07358 t07024)
(.stop 191 t07361 t07024))
(.left true 685443878173828125000000000
(.stop 159 t07358 t07025)
(.stop 159 t07361 t07025)))))
(.left false 687500000000000000000000000
(.left true 685443878173828125000000000
(.right true 6875000000000000000000000
(.left false 656250000000000000000000000
(.stop 191 t07353 t07028)
(.stop 191 t07354 t07028))
(.right true 23203125000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t07353 t07029)
(.stop 159 t07354 t07029))
(.stop 191 t07363 t07030)))
(.right true 6875000000000000000000000
(.left false 656250000000000000000000000
(.stop 191 t07355 t07028)
(.stop 191 t07356 t07028))
(.right true 23203125000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t07355 t07029)
(.stop 159 t07356 t07029))
(.stop 159 t07364 t07030))))
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.stop 255 t07358 t07028)
(.stop 255 t07361 t07028))
(.left true 685443878173828125000000000
(.right true 23203125000000000000000000
(.stop 191 t07358 t07029)
(.stop 159 t07358 t07030))
(.right true 23203125000000000000000000
(.stop 191 t07361 t07029)
(.stop 159 t07361 t07030))))))
(.left false 687500000000000000000000000
(.right false 249000000000000000000000000
(.left true 817775726318359375000000000
(.right true 6875000000000000000000000
(.left false 656250000000000000000000000
(.stop 191 t07365 t07023)
(.stop 159 t07366 t07023))
(.right true 23203125000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t07365 t07024)
(.stop 159 t07366 t07024))
(.stop 127 t07368 t07025)))
(.right true 6875000000000000000000000
(.stop 255 t07367 t07023)
(.left false 656250000000000000000000000
(.stop 127 t07371 t07027)
(.stop 127 t07372 t07027))))
(.left true 817775726318359375000000000
(.right true 6875000000000000000000000
(.left false 656250000000000000000000000
(.stop 159 t07365 t07028)
(.stop 159 t07366 t07028))
(.left false 656250000000000000000000000
(.stop 191 t07365 t07032)
(.stop 159 t07366 t07032)))
(.left false 656250000000000000000000000
(.stop 159 t07371 t07031)
(.stop 159 t07372 t07031))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.stop 255 t07369 t07023)
(.stop 159 t07370 t07023))
(.left true 817775726318359375000000000
(.right true 23203125000000000000000000
(.stop 191 t07369 t07024)
(.stop 127 t07369 t07025))
(.right true 23203125000000000000000000
(.stop 127 t07370 t07024)
(.stop 95 t07370 t07025))))
(.left true 817775726318359375000000000
(.right true 6875000000000000000000000
(.stop 255 t07369 t07028)
(.right true 23203125000000000000000000
(.stop 159 t07369 t07029)
(.stop 127 t07369 t07030)))
(.right true 6875000000000000000000000
(.stop 159 t07370 t07028)
(.stop 159 t07370 t07032)))))))
(.left true 1046600341796875000000000000
(.right false 166000000000000000000000000
(.left false 687500000000000000000000000
(.left true 966129302978515625000000000
(.right false 83000000000000000000000000
(.stop 127 t07373 t07034)
(.stop 159 t07373 t07036))
(.stop 95 t07374 t07039))
(.right false 83000000000000000000000000
(.left true 966129302978515625000000000
(.right true 6875000000000000000000000
(.stop 127 t07375 t07002)
(.stop 95 t07375 t07042))
(.stop 95 t07376 t07034))
(.left true 966129302978515625000000000
(.right true 6875000000000000000000000
(.stop 127 t07375 t07009)
(.stop 95 t07375 t07043))
(.stop 95 t07376 t07036))))
(.left false 687500000000000000000000000
(.right false 249000000000000000000000000
(.left true 966129302978515625000000000
(.stop 127 t07373 t07026)
(.stop 95 t07374 t07026))
(.left true 966129302978515625000000000
(.stop 127 t07373 t07031)
(.stop 95 t07374 t07031)))
(.right false 249000000000000000000000000
(.left true 966129302978515625000000000
(.stop 159 t07375 t07026)
(.stop 95 t07376 t07026))
(.left true 966129302978515625000000000
(.stop 127 t07375 t07031)
(.stop 95 t07376 t07031)))))
(.left false 687500000000000000000000000
(.stop 63 t07377 t07157)
(.stop 95 t07378 t07157)))))
(.left false 625000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.stop 47 t07379 t07157)
(.stop 31 t07380 t07157))
(.stop 31 t07381 t07157))
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.stop 47 t07382 t07157)
(.stop 47 t07383 t07157))
(.stop 31 t07384 t07157))))
(.left true 3349609375000000000000000000
(.left false 625000000000000000000000000
(.left true 2681884765625000000000000000
(.stop 23 t07385 t07157)
(.stop 15 t07386 t07157))
(.left true 2681884765625000000000000000
(.stop 23 t07387 t07157)
(.stop 15 t07388 t07157)))
(.left false 625000000000000000000000000
(.left true 4119873046875000000000000000
(.stop 15 t07389 t07157)
(.stop 15 t07390 t07157))
(.left true 4119873046875000000000000000
(.stop 15 t07391 t07157)
(.stop 15 t07392 t07157))))))
(.left true 625000000000000000000000000
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07393 t07002)
(.right true 23203125000000000000000000
(.stop 95 t07393 t07006)
(.stop 95 t07393 t07007)))
(.right true 6875000000000000000000000
(.stop 95 t07393 t07009)
(.right true 23203125000000000000000000
(.stop 95 t07393 t07010)
(.stop 127 t07393 t07011))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07393 t07023)
(.right true 23203125000000000000000000
(.stop 95 t07393 t07024)
(.stop 127 t07393 t07025)))
(.right true 6875000000000000000000000
(.stop 95 t07393 t07028)
(.right true 23203125000000000000000000
(.stop 95 t07393 t07029)
(.stop 127 t07393 t07030)))))
(.left true 263671875000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t07394 t07002)
(.left false 875000000000000000000000000
(.stop 95 t07395 t07002)
(.stop 95 t07396 t07002)))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t07394 t07006)
(.left false 875000000000000000000000000
(.stop 127 t07395 t07006)
(.stop 95 t07396 t07006)))
(.left false 875000000000000000000000000
(.stop 191 t07397 t07007)
(.stop 127 t07398 t07007))))
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t07394 t07009)
(.left false 875000000000000000000000000
(.stop 95 t07395 t07009)
(.stop 95 t07396 t07009)))
(.right true 23203125000000000000000000
(.left true 152587890625000000000000000
(.stop 127 t07394 t07010)
(.left false 875000000000000000000000000
(.stop 127 t07395 t07010)
(.stop 95 t07396 t07010)))
(.right false 124500000000000000000000000
(.left false 875000000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t07399 t07019)
(.stop 127 t07395 t07019))
(.stop 127 t07398 t07019))
(.left false 875000000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t07399 t07020)
(.stop 127 t07395 t07020))
(.stop 159 t07398 t07020))))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 152587890625000000000000000
(.stop 95 t07394 t07023)
(.stop 159 t07400 t07023))
(.left true 152587890625000000000000000
(.right true 23203125000000000000000000
(.stop 127 t07394 t07024)
(.right false 207500000000000000000000000
(.stop 127 t07394 t07084)
(.stop 127 t07394 t07085)))
(.right true 23203125000000000000000000
(.left false 875000000000000000000000000
(.stop 127 t07395 t07024)
(.stop 95 t07396 t07024))
(.left false 875000000000000000000000000
(.stop 127 t07395 t07025)
(.stop 127 t07396 t07025)))))
(.left true 152587890625000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07394 t07028)
(.right true 23203125000000000000000000
(.stop 127 t07394 t07029)
(.stop 127 t07394 t07030)))
(.left false 875000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t07395 t07028)
(.right true 23203125000000000000000000
(.stop 127 t07395 t07029)
(.stop 127 t07395 t07030)))
(.right true 6875000000000000000000000
(.stop 95 t07396 t07028)
(.right true 23203125000000000000000000
(.stop 95 t07396 t07029)
(.stop 127 t07396 t07030)))))))
(.right false 166000000000000000000000000
(.left false 875000000000000000000000000
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t07401 t07002)
(.stop 127 t07402 t07002))
(.right true 23203125000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t07401 t07006)
(.stop 127 t07402 t07006))
(.right false 41500000000000000000000000
(.stop 159 t07403 t07404)
(.stop 191 t07403 t07405))))
(.right true 6875000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t07401 t07009)
(.stop 127 t07402 t07009))
(.right true 23203125000000000000000000
(.left true 335235595703125000000000000
(.stop 127 t07401 t07010)
(.stop 127 t07402 t07010))
(.right false 124500000000000000000000000
(.left true 335235595703125000000000000
(.stop 127 t07401 t07019)
(.stop 127 t07402 t07019))
(.left true 335235595703125000000000000
(.stop 127 t07401 t07020)
(.stop 127 t07402 t07020))))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.left false 812500000000000000000000000
(.stop 159 t07406 t07002)
(.stop 127 t07407 t07002))
(.left false 812500000000000000000000000
(.left true 568218231201171875000000000
(.stop 127 t07408 t07002)
(.stop 159 t07409 t07002))
(.stop 191 t07410 t07002)))
(.left true 514984130859375000000000000
(.right true 23203125000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t07406 t07006)
(.stop 127 t07407 t07006))
(.left false 812500000000000000000000000
(.stop 127 t07406 t07007)
(.stop 127 t07407 t07007)))
(.right true 23203125000000000000000000
(.left false 812500000000000000000000000
(.right false 41500000000000000000000000
(.stop 159 t07411 t07412)
(.stop 191 t07411 t07413))
(.stop 159 t07410 t07006))
(.left false 812500000000000000000000000
(.stop 127 t07411 t07007)
(.stop 127 t07410 t07007)))))
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.left false 812500000000000000000000000
(.stop 127 t07406 t07009)
(.stop 127 t07407 t07009))
(.left false 812500000000000000000000000
(.left true 568218231201171875000000000
(.stop 127 t07408 t07009)
(.stop 159 t07409 t07009))
(.stop 191 t07410 t07009)))
(.right true 23203125000000000000000000
(.left true 514984130859375000000000000
(.right false 124500000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t07406 t07082)
(.stop 127 t07407 t07082))
(.stop 255 t07414 t07083))
(.left false 812500000000000000000000000
(.right false 124500000000000000000000000
(.stop 191 t07411 t07082)
(.stop 191 t07411 t07083))
(.right false 124500000000000000000000000
(.stop 159 t07410 t07082)
(.stop 159 t07410 t07083))))
(.left true 514984130859375000000000000
(.right false 124500000000000000000000000
(.stop 191 t07414 t07019)
(.left false 812500000000000000000000000
(.stop 127 t07406 t07020)
(.stop 127 t07407 t07020)))
(.left false 812500000000000000000000000
(.right false 124500000000000000000000000
(.stop 127 t07411 t07019)
(.stop 159 t07411 t07020))
(.stop 159 t07410 t07011)))))))
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t07415 t07002)
(.stop 127 t07416 t07002))
(.right true 23203125000000000000000000
(.right false 41500000000000000000000000
(.stop 127 t07417 t07412)
(.stop 159 t07417 t07413))
(.stop 159 t07417 t07007)))
(.right true 6875000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t07415 t07009)
(.stop 127 t07416 t07009))
(.right true 23203125000000000000000000
(.right false 124500000000000000000000000
(.stop 159 t07417 t07082)
(.stop 159 t07417 t07083))
(.right false 124500000000000000000000000
(.stop 159 t07417 t07019)
(.stop 159 t07417 t07020)))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.stop 159 t07418 t07002)
(.left false 937500000000000000000000000
(.stop 159 t07419 t07002)
(.stop 127 t07420 t07002)))
(.right true 23203125000000000000000000
(.left true 514984130859375000000000000
(.stop 159 t07418 t07006)
(.left false 937500000000000000000000000
(.stop 127 t07419 t07006)
(.stop 127 t07420 t07006)))
(.left true 514984130859375000000000000
(.stop 159 t07418 t07007)
(.left false 937500000000000000000000000
(.stop 127 t07419 t07007)
(.stop 95 t07420 t07007)))))
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.stop 159 t07418 t07009)
(.left false 937500000000000000000000000
(.stop 159 t07419 t07009)
(.stop 127 t07420 t07009)))
(.right true 23203125000000000000000000
(.left true 514984130859375000000000000
(.right false 124500000000000000000000000
(.stop 159 t07418 t07082)
(.stop 159 t07418 t07083))
(.left false 937500000000000000000000000
(.stop 159 t07419 t07010)
(.stop 127 t07420 t07010)))
(.left true 514984130859375000000000000
(.right false 124500000000000000000000000
(.stop 127 t07418 t07019)
(.stop 159 t07418 t07020))
(.right false 124500000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t07419 t07019)
(.stop 95 t07420 t07019))
(.left false 937500000000000000000000000
(.stop 127 t07419 t07020)
(.stop 95 t07420 t07020)))))))))
(.left false 875000000000000000000000000
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t07401 t07023)
(.stop 127 t07402 t07023))
(.right true 23203125000000000000000000
(.left true 335235595703125000000000000
(.stop 127 t07401 t07024)
(.stop 127 t07402 t07024))
(.left true 335235595703125000000000000
(.stop 127 t07401 t07025)
(.right false 207500000000000000000000000
(.stop 127 t07402 t07084)
(.stop 127 t07402 t07085)))))
(.right true 6875000000000000000000000
(.left true 335235595703125000000000000
(.stop 95 t07401 t07028)
(.stop 127 t07402 t07028))
(.left true 335235595703125000000000000
(.stop 159 t07401 t07032)
(.right true 23203125000000000000000000
(.stop 127 t07402 t07029)
(.stop 159 t07402 t07030)))))
(.right false 249000000000000000000000000
(.left true 514984130859375000000000000
(.right true 6875000000000000000000000
(.stop 255 t07414 t07023)
(.right true 23203125000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t07406 t07024)
(.stop 127 t07407 t07024))
(.left false 812500000000000000000000000
(.stop 159 t07406 t07025)
(.stop 127 t07407 t07025))))
(.right true 6875000000000000000000000
(.left false 812500000000000000000000000
(.stop 255 t07411 t07023)
(.stop 191 t07410 t07023))
(.right true 23203125000000000000000000
(.left false 812500000000000000000000000
(.stop 255 t07411 t07024)
(.stop 191 t07410 t07024))
(.left false 812500000000000000000000000
(.right false 207500000000000000000000000
(.stop 159 t07411 t07084)
(.stop 159 t07411 t07085))
(.stop 159 t07410 t07025)))))
(.left true 514984130859375000000000000
(.right true 6875000000000000000000000
(.stop 255 t07414 t07028)
(.right true 23203125000000000000000000
(.stop 319 t07414 t07029)
(.left false 812500000000000000000000000
(.stop 159 t07406 t07030)
(.stop 127 t07407 t07030))))
(.left false 812500000000000000000000000
(.right true 6875000000000000000000000
(.stop 255 t07411 t07028)
(.right true 23203125000000000000000000
(.stop 255 t07411 t07029)
(.stop 191 t07411 t07030)))
(.right true 6875000000000000000000000
(.stop 191 t07410 t07028)
(.right true 23203125000000000000000000
(.stop 191 t07410 t07029)
(.stop 159 t07410 t07030)))))))
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t07417 t07023)
(.right true 23203125000000000000000000
(.stop 159 t07417 t07024)
(.right false 207500000000000000000000000
(.stop 159 t07417 t07084)
(.stop 159 t07417 t07085))))
(.right true 6875000000000000000000000
(.stop 127 t07417 t07028)
(.right true 23203125000000000000000000
(.stop 159 t07417 t07029)
(.left true 335235595703125000000000000
(.stop 127 t07415 t07030)
(.stop 127 t07416 t07030)))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 514984130859375000000000000
(.stop 159 t07418 t07023)
(.left false 937500000000000000000000000
(.stop 159 t07419 t07023)
(.stop 127 t07420 t07023)))
(.left true 514984130859375000000000000
(.right true 23203125000000000000000000
(.stop 159 t07418 t07024)
(.right false 207500000000000000000000000
(.stop 159 t07418 t07084)
(.stop 159 t07418 t07085)))
(.right true 23203125000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t07419 t07024)
(.stop 127 t07420 t07024))
(.left false 937500000000000000000000000
(.stop 127 t07419 t07025)
(.stop 127 t07420 t07025)))))
(.left true 514984130859375000000000000
(.right true 6875000000000000000000000
(.stop 159 t07418 t07028)
(.right true 23203125000000000000000000
(.stop 159 t07418 t07029)
(.stop 159 t07418 t07030)))
(.right true 6875000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t07419 t07028)
(.stop 127 t07420 t07028))
(.left false 937500000000000000000000000
(.right true 23203125000000000000000000
(.stop 159 t07419 t07029)
(.stop 127 t07419 t07030))
(.stop 159 t07420 t07032))))))))))
(.left true 2109375000000000000000000000
(.left true 1220703125000000000000000000
(.left false 875000000000000000000000000
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.left true 749664306640625000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left false 812500000000000000000000000
(.left true 685443878173828125000000000
(.stop 191 t07421 t07002)
(.stop 191 t07422 t07002))
(.left true 685443878173828125000000000
(.stop 159 t07423 t07002)
(.stop 159 t07424 t07002)))
(.left false 812500000000000000000000000
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.stop 159 t07421 t07006)
(.stop 159 t07422 t07006))
(.stop 127 t07425 t07007))
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.stop 127 t07423 t07006)
(.stop 159 t07424 t07006))
(.stop 127 t07426 t07007))))
(.right true 6875000000000000000000000
(.left false 812500000000000000000000000
(.left true 685443878173828125000000000
(.stop 191 t07421 t07009)
(.stop 191 t07422 t07009))
(.left true 685443878173828125000000000
(.stop 159 t07423 t07009)
(.stop 159 t07424 t07009)))
(.left false 812500000000000000000000000
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.stop 191 t07421 t07010)
(.stop 159 t07422 t07010))
(.right false 124500000000000000000000000
(.stop 127 t07425 t07019)
(.stop 159 t07425 t07020)))
(.right true 23203125000000000000000000
(.right false 124500000000000000000000000
(.stop 191 t07426 t07082)
(.stop 191 t07426 t07083))
(.stop 191 t07426 t07011)))))
(.right false 83000000000000000000000000
(.left false 812500000000000000000000000
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t07427 t07002)
(.stop 159 t07428 t07002))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t07427 t07006)
(.stop 127 t07428 t07006))
(.stop 127 t07429 t07007)))
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t07430 t07002)
(.stop 159 t07431 t07002))
(.right true 23203125000000000000000000
(.stop 159 t07432 t07006)
(.stop 95 t07432 t07007))))
(.left false 812500000000000000000000000
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t07427 t07009)
(.stop 159 t07428 t07009))
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t07427 t07010)
(.stop 127 t07428 t07010))
(.stop 127 t07429 t07011)))
(.right true 6875000000000000000000000
(.stop 255 t07432 t07009)
(.right true 23203125000000000000000000
(.left true 817775726318359375000000000
(.stop 127 t07430 t07010)
(.stop 127 t07431 t07010))
(.stop 127 t07432 t07011))))))
(.left true 749664306640625000000000000
(.right false 249000000000000000000000000
(.left false 812500000000000000000000000
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.stop 191 t07421 t07023)
(.stop 191 t07422 t07023))
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.stop 159 t07421 t07024)
(.stop 159 t07422 t07024))
(.left true 685443878173828125000000000
(.stop 159 t07421 t07025)
(.stop 127 t07422 t07025))))
(.right true 6875000000000000000000000
(.stop 319 t07426 t07023)
(.right true 23203125000000000000000000
(.left true 685443878173828125000000000
(.stop 159 t07423 t07024)
(.stop 159 t07424 t07024))
(.stop 159 t07426 t07025))))
(.left false 812500000000000000000000000
(.right true 6875000000000000000000000
(.left true 685443878173828125000000000
(.stop 191 t07421 t07028)
(.stop 191 t07422 t07028))
(.left true 685443878173828125000000000
(.right true 23203125000000000000000000
(.stop 159 t07421 t07029)
(.stop 159 t07421 t07030))
(.right true 23203125000000000000000000
(.stop 159 t07422 t07029)
(.stop 127 t07422 t07030))))
(.right true 6875000000000000000000000
(.stop 319 t07426 t07028)
(.right true 23203125000000000000000000
(.stop 255 t07426 t07029)
(.stop 159 t07426 t07030)))))
(.right false 249000000000000000000000000
(.left false 812500000000000000000000000
(.right true 6875000000000000000000000
(.left true 817775726318359375000000000
(.stop 159 t07427 t07023)
(.stop 159 t07428 t07023))
(.left true 817775726318359375000000000
(.right true 23203125000000000000000000
(.stop 159 t07427 t07024)
(.stop 127 t07427 t07025))
(.stop 159 t07428 t07027)))
(.right true 6875000000000000000000000
(.stop 191 t07432 t07023)
(.right true 23203125000000000000000000
(.stop 191 t07432 t07024)
(.stop 127 t07432 t07025))))
(.left false 812500000000000000000000000
(.left true 817775726318359375000000000
(.right true 6875000000000000000000000
(.stop 159 t07427 t07028)
(.stop 191 t07427 t07032))
(.right true 6875000000000000000000000
(.stop 159 t07428 t07028)
(.stop 159 t07428 t07032)))
(.left true 817775726318359375000000000
(.right true 6875000000000000000000000
(.stop 159 t07430 t07028)
(.stop 159 t07430 t07032))
(.stop 191 t07431 t07031))))))
(.left true 1046600341796875000000000000
(.right false 166000000000000000000000000
(.left false 812500000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t07433 t07002)
(.stop 159 t07433 t07042))
(.right true 6875000000000000000000000
(.stop 159 t07433 t07009)
(.left true 966129302978515625000000000
(.stop 95 t07434 t07043)
(.stop 95 t07435 t07043))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t07436 t07002)
(.stop 127 t07436 t07042))
(.right true 6875000000000000000000000
(.stop 159 t07436 t07009)
(.right true 23203125000000000000000000
(.stop 127 t07436 t07010)
(.stop 95 t07436 t07011)))))
(.left false 812500000000000000000000000
(.right false 249000000000000000000000000
(.left true 966129302978515625000000000
(.stop 159 t07434 t07026)
(.stop 95 t07435 t07026))
(.left true 966129302978515625000000000
(.stop 127 t07434 t07031)
(.stop 95 t07435 t07031)))
(.right false 249000000000000000000000000
(.left true 966129302978515625000000000
(.stop 159 t07437 t07026)
(.stop 95 t07438 t07026))
(.left true 966129302978515625000000000
(.stop 127 t07437 t07031)
(.stop 95 t07438 t07031)))))
(.left false 812500000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t07439 t07039)
(.stop 95 t07439 t07058))
(.right false 166000000000000000000000000
(.stop 95 t07440 t07039)
(.stop 95 t07440 t07058)))))
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.left false 937500000000000000000000000
(.stop 191 t07441 t07002)
(.stop 191 t07442 t07002))
(.left false 937500000000000000000000000
(.right true 23203125000000000000000000
(.stop 159 t07441 t07006)
(.stop 127 t07441 t07007))
(.right true 23203125000000000000000000
(.stop 159 t07442 t07006)
(.stop 95 t07442 t07007))))
(.left false 937500000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t07443 t07002)
(.right true 23203125000000000000000000
(.stop 127 t07443 t07006)
(.stop 95 t07443 t07007)))
(.right true 6875000000000000000000000
(.stop 159 t07444 t07002)
(.right true 23203125000000000000000000
(.stop 127 t07444 t07006)
(.stop 95 t07444 t07007)))))
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.left false 937500000000000000000000000
(.stop 191 t07441 t07009)
(.stop 191 t07442 t07009))
(.right true 23203125000000000000000000
(.left false 937500000000000000000000000
(.right false 124500000000000000000000000
(.stop 159 t07441 t07082)
(.stop 159 t07441 t07083))
(.stop 159 t07442 t07010))
(.left false 937500000000000000000000000
(.stop 127 t07441 t07011)
(.stop 127 t07442 t07011))))
(.left false 937500000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t07443 t07009)
(.right true 23203125000000000000000000
(.stop 159 t07443 t07010)
(.stop 95 t07443 t07011)))
(.right true 6875000000000000000000000
(.stop 159 t07444 t07009)
(.right true 23203125000000000000000000
(.stop 127 t07444 t07010)
(.stop 95 t07444 t07011))))))
(.right false 249000000000000000000000000
(.left true 749664306640625000000000000
(.right true 6875000000000000000000000
(.left false 937500000000000000000000000
(.stop 191 t07441 t07023)
(.stop 191 t07442 t07023))
(.left false 937500000000000000000000000
(.right true 23203125000000000000000000
(.stop 191 t07441 t07024)
(.stop 127 t07441 t07025))
(.right true 23203125000000000000000000
(.stop 159 t07442 t07024)
(.stop 127 t07442 t07025))))
(.left false 937500000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t07443 t07023)
(.right true 23203125000000000000000000
(.stop 159 t07443 t07024)
(.stop 95 t07443 t07025)))
(.right true 6875000000000000000000000
(.stop 159 t07444 t07023)
(.right true 23203125000000000000000000
(.stop 127 t07444 t07024)
(.stop 95 t07444 t07025)))))
(.left true 749664306640625000000000000
(.left false 937500000000000000000000000
(.right true 6875000000000000000000000
(.stop 191 t07441 t07028)
(.right true 23203125000000000000000000
(.stop 191 t07441 t07029)
(.stop 159 t07441 t07030)))
(.right true 6875000000000000000000000
(.stop 159 t07442 t07028)
(.right true 23203125000000000000000000
(.stop 159 t07442 t07029)
(.stop 127 t07442 t07030))))
(.left false 937500000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t07443 t07028)
(.stop 191 t07443 t07032))
(.right true 6875000000000000000000000
(.stop 159 t07444 t07028)
(.stop 159 t07444 t07032))))))
(.right false 166000000000000000000000000
(.left true 1046600341796875000000000000
(.left false 937500000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t07445 t07002)
(.stop 127 t07445 t07042))
(.right true 6875000000000000000000000
(.stop 127 t07445 t07009)
(.right true 23203125000000000000000000
(.stop 127 t07445 t07010)
(.stop 95 t07445 t07011))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t07446 t07002)
(.stop 127 t07446 t07042))
(.right true 6875000000000000000000000
(.stop 127 t07446 t07009)
(.stop 127 t07446 t07043))))
(.left false 937500000000000000000000000
(.stop 95 t07447 t07039)
(.stop 95 t07448 t07039)))
(.left true 1046600341796875000000000000
(.left false 937500000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t07445 t07023)
(.stop 127 t07445 t07027))
(.stop 159 t07445 t07031))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t07446 t07023)
(.stop 127 t07446 t07027))
(.stop 159 t07446 t07031)))
(.left false 937500000000000000000000000
(.stop 95 t07447 t07058)
(.stop 95 t07448 t07058))))))
(.left false 875000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.stop 95 t07449 t07157)
(.stop 47 t07450 t07157))
(.stop 47 t07451 t07157))
(.left true 1624755859375000000000000000
(.left false 937500000000000000000000000
(.left true 1413116455078125000000000000
(.stop 47 t07452 t07157)
(.stop 47 t07453 t07157))
(.left true 1413116455078125000000000000
(.stop 47 t07454 t07157)
(.stop 47 t07455 t07157)))
(.left false 937500000000000000000000000
(.stop 31 t07456 t07157)
(.stop 31 t07457 t07157)))))
(.left true 3349609375000000000000000000
(.left false 875000000000000000000000000
(.left true 2681884765625000000000000000
(.stop 23 t07458 t07157)
(.stop 23 t07459 t07157))
(.left true 2681884765625000000000000000
(.stop 31 t07460 t07157)
(.stop 23 t07461 t07157)))
(.left false 875000000000000000000000000
(.left true 4119873046875000000000000000
(.stop 15 t07462 t07157)
(.stop 15 t07463 t07157))
(.left true 4119873046875000000000000000
(.stop 23 t07464 t07157)
(.left false 937500000000000000000000000
(.stop 11 t07465 t07157)
(.stop 11 t07466 t07157)))))))))

theorem tree00_ok : Route.test 92 359 62746847424274 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  have ha : i = false := hi.resolve_right (by norm_num [wide,row,Band.L])
  have hb : j = false := hj.resolve_right (by norm_num [narrow,row,Band.L])
  subst i j
  exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R019
