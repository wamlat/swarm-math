import Subthree.CheckedTree
import Subthree.Sides.Part001

/-! All 398 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R038
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b2,6,0,-62,64955458,45708342923245⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨120,92,0,620⟩
def gy : Grid := ⟨0,92,0,0⟩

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

def t00000 : Card gx false := ⟨Group001.side00000,Group001.side00000_sound⟩
def t00001 : Card gy true := ⟨Group001.side00001,Group001.side00001_sound⟩
def t00002 : Card gx false := ⟨Group001.side00002,Group001.side00002_sound⟩
def t00003 : Card gy true := ⟨Group001.side00003,Group001.side00003_sound⟩
def t00004 : Card gx false := ⟨Group001.side00004,Group001.side00004_sound⟩
def t00005 : Card gx false := ⟨Group001.side00005,Group001.side00005_sound⟩
def t00006 : Card gy true := ⟨Group001.side00006,Group001.side00006_sound⟩
def t00007 : Card gx false := ⟨Group001.side00007,Group001.side00007_sound⟩
def t00008 : Card gy true := ⟨Group001.side00008,Group001.side00008_sound⟩
def t00009 : Card gx false := ⟨Group001.side00009,Group001.side00009_sound⟩
def t00010 : Card gy true := ⟨Group001.side00010,Group001.side00010_sound⟩
def t00011 : Card gy true := ⟨Group001.side00011,Group001.side00011_sound⟩
def t00012 : Card gy true := ⟨Group001.side00012,Group001.side00012_sound⟩
def t00013 : Card gx false := ⟨Group001.side00013,Group001.side00013_sound⟩
def t00014 : Card gx false := ⟨Group001.side00014,Group001.side00014_sound⟩
def t00015 : Card gy true := ⟨Group001.side00015,Group001.side00015_sound⟩
def t00016 : Card gx false := ⟨Group001.side00016,Group001.side00016_sound⟩
def t00017 : Card gx false := ⟨Group001.side00017,Group001.side00017_sound⟩
def t00018 : Card gx false := ⟨Group001.side00018,Group001.side00018_sound⟩
def t00019 : Card gx false := ⟨Group001.side00019,Group001.side00019_sound⟩
def t00020 : Card gx false := ⟨Group001.side00020,Group001.side00020_sound⟩
def t00021 : Card gx false := ⟨Group001.side00021,Group001.side00021_sound⟩
def t00022 : Card gx false := ⟨Group001.side00022,Group001.side00022_sound⟩
def t00023 : Card gx false := ⟨Group001.side00023,Group001.side00023_sound⟩
def t00024 : Card gx false := ⟨Group001.side00024,Group001.side00024_sound⟩
def t00025 : Card gx false := ⟨Group001.side00025,Group001.side00025_sound⟩
def t00026 : Card gx false := ⟨Group001.side00026,Group001.side00026_sound⟩
def t00027 : Card gx false := ⟨Group001.side00027,Group001.side00027_sound⟩
def t00028 : Card gx false := ⟨Group001.side00028,Group001.side00028_sound⟩
def t00029 : Card gx false := ⟨Group001.side00029,Group001.side00029_sound⟩
def t00030 : Card gx false := ⟨Group001.side00030,Group001.side00030_sound⟩
def t00031 : Card gx false := ⟨Group001.side00031,Group001.side00031_sound⟩
def t00032 : Card gx false := ⟨Group001.side00032,Group001.side00032_sound⟩
def t00033 : Card gx false := ⟨Group001.side00033,Group001.side00033_sound⟩
def t00034 : Card gx false := ⟨Group001.side00034,Group001.side00034_sound⟩
def t00035 : Card gx false := ⟨Group001.side00035,Group001.side00035_sound⟩
def t00036 : Card gx false := ⟨Group001.side00036,Group001.side00036_sound⟩
def t00037 : Card gx false := ⟨Group001.side00037,Group001.side00037_sound⟩
def t00038 : Card gx false := ⟨Group001.side00038,Group001.side00038_sound⟩
def t00039 : Card gx false := ⟨Group001.side00039,Group001.side00039_sound⟩
def t00040 : Card gx false := ⟨Group001.side00040,Group001.side00040_sound⟩
def t00041 : Card gx false := ⟨Group001.side00041,Group001.side00041_sound⟩
def t00042 : Card gx false := ⟨Group001.side00042,Group001.side00042_sound⟩
def t00043 : Card gx false := ⟨Group001.side00043,Group001.side00043_sound⟩
def t00044 : Card gx false := ⟨Group001.side00044,Group001.side00044_sound⟩
def t00045 : Card gx false := ⟨Group001.side00045,Group001.side00045_sound⟩
def t00046 : Card gx false := ⟨Group001.side00046,Group001.side00046_sound⟩
def t00047 : Card gx false := ⟨Group001.side00047,Group001.side00047_sound⟩
def t00048 : Card gx false := ⟨Group001.side00048,Group001.side00048_sound⟩
def t00049 : Card gx false := ⟨Group001.side00049,Group001.side00049_sound⟩
def t00050 : Card gx false := ⟨Group001.side00050,Group001.side00050_sound⟩
def t00051 : Card gx false := ⟨Group001.side00051,Group001.side00051_sound⟩
def t00052 : Card gx false := ⟨Group001.side00052,Group001.side00052_sound⟩
def t00053 : Card gx false := ⟨Group001.side00053,Group001.side00053_sound⟩
def t00054 : Card gx false := ⟨Group001.side00054,Group001.side00054_sound⟩
def t00055 : Card gx false := ⟨Group001.side00055,Group001.side00055_sound⟩
def t00056 : Card gx false := ⟨Group001.side00056,Group001.side00056_sound⟩
def t00057 : Card gx false := ⟨Group001.side00057,Group001.side00057_sound⟩
def t00058 : Card gx false := ⟨Group001.side00058,Group001.side00058_sound⟩
def t00059 : Card gx false := ⟨Group001.side00059,Group001.side00059_sound⟩
def t00060 : Card gx false := ⟨Group001.side00060,Group001.side00060_sound⟩
def t00061 : Card gx false := ⟨Group001.side00061,Group001.side00061_sound⟩
def t00062 : Card gx false := ⟨Group001.side00062,Group001.side00062_sound⟩
def t00063 : Card gx false := ⟨Group001.side00063,Group001.side00063_sound⟩
def t00064 : Card gx false := ⟨Group001.side00064,Group001.side00064_sound⟩
def t00065 : Card gx false := ⟨Group001.side00065,Group001.side00065_sound⟩
def t00066 : Card gx false := ⟨Group001.side00066,Group001.side00066_sound⟩
def t00067 : Card gx false := ⟨Group001.side00067,Group001.side00067_sound⟩
def t00068 : Card gx false := ⟨Group001.side00068,Group001.side00068_sound⟩
def t00069 : Card gx false := ⟨Group001.side00069,Group001.side00069_sound⟩
def t00070 : Card gx false := ⟨Group001.side00070,Group001.side00070_sound⟩
def t00071 : Card gx false := ⟨Group001.side00071,Group001.side00071_sound⟩
def t00072 : Card gx false := ⟨Group001.side00072,Group001.side00072_sound⟩
def t00073 : Card gx false := ⟨Group001.side00073,Group001.side00073_sound⟩
def t00074 : Card gx false := ⟨Group001.side00074,Group001.side00074_sound⟩
def t00075 : Card gx false := ⟨Group001.side00075,Group001.side00075_sound⟩
def t00076 : Card gx false := ⟨Group001.side00076,Group001.side00076_sound⟩
def t00077 : Card gx false := ⟨Group001.side00077,Group001.side00077_sound⟩
def t00078 : Card gx false := ⟨Group001.side00078,Group001.side00078_sound⟩
def t00079 : Card gx false := ⟨Group001.side00079,Group001.side00079_sound⟩
def t00080 : Card gx false := ⟨Group001.side00080,Group001.side00080_sound⟩
def t00081 : Card gx false := ⟨Group001.side00081,Group001.side00081_sound⟩
def t00082 : Card gx false := ⟨Group001.side00082,Group001.side00082_sound⟩
def t00083 : Card gx false := ⟨Group001.side00083,Group001.side00083_sound⟩
def t00084 : Card gx false := ⟨Group001.side00084,Group001.side00084_sound⟩
def t00085 : Card gx false := ⟨Group001.side00085,Group001.side00085_sound⟩
def t00086 : Card gx false := ⟨Group001.side00086,Group001.side00086_sound⟩
def t00087 : Card gx false := ⟨Group001.side00087,Group001.side00087_sound⟩
def t00088 : Card gx false := ⟨Group001.side00088,Group001.side00088_sound⟩
def t00089 : Card gx false := ⟨Group001.side00089,Group001.side00089_sound⟩
def t00090 : Card gx false := ⟨Group001.side00090,Group001.side00090_sound⟩
def t00091 : Card gx false := ⟨Group001.side00091,Group001.side00091_sound⟩
def t00092 : Card gx false := ⟨Group001.side00092,Group001.side00092_sound⟩
def t00093 : Card gx false := ⟨Group001.side00093,Group001.side00093_sound⟩
def t00094 : Card gx false := ⟨Group001.side00094,Group001.side00094_sound⟩
def t00095 : Card gx false := ⟨Group001.side00095,Group001.side00095_sound⟩
def t00096 : Card gx false := ⟨Group001.side00096,Group001.side00096_sound⟩
def t00097 : Card gx false := ⟨Group001.side00097,Group001.side00097_sound⟩
def t00098 : Card gx false := ⟨Group001.side00098,Group001.side00098_sound⟩
def t00099 : Card gx false := ⟨Group001.side00099,Group001.side00099_sound⟩
def t00100 : Card gx false := ⟨Group001.side00100,Group001.side00100_sound⟩
def t00101 : Card gx false := ⟨Group001.side00101,Group001.side00101_sound⟩
def t00102 : Card gx false := ⟨Group001.side00102,Group001.side00102_sound⟩
def t00103 : Card gx false := ⟨Group001.side00103,Group001.side00103_sound⟩
def t00104 : Card gx false := ⟨Group001.side00104,Group001.side00104_sound⟩
def t00105 : Card gx false := ⟨Group001.side00105,Group001.side00105_sound⟩
def t00106 : Card gx false := ⟨Group001.side00106,Group001.side00106_sound⟩
def t00107 : Card gx false := ⟨Group001.side00107,Group001.side00107_sound⟩
def t00108 : Card gx false := ⟨Group001.side00108,Group001.side00108_sound⟩
def t00109 : Card gx false := ⟨Group001.side00109,Group001.side00109_sound⟩
def t00110 : Card gx false := ⟨Group001.side00110,Group001.side00110_sound⟩
def t00111 : Card gx false := ⟨Group001.side00111,Group001.side00111_sound⟩
def t00112 : Card gx false := ⟨Group001.side00112,Group001.side00112_sound⟩
def t00113 : Card gx false := ⟨Group001.side00113,Group001.side00113_sound⟩
def t00114 : Card gx false := ⟨Group001.side00114,Group001.side00114_sound⟩
def t00115 : Card gx false := ⟨Group001.side00115,Group001.side00115_sound⟩
def t00116 : Card gx false := ⟨Group001.side00116,Group001.side00116_sound⟩
def t00117 : Card gx false := ⟨Group001.side00117,Group001.side00117_sound⟩
def t00118 : Card gx false := ⟨Group001.side00118,Group001.side00118_sound⟩
def t00119 : Card gx false := ⟨Group001.side00119,Group001.side00119_sound⟩
def t00120 : Card gx false := ⟨Group001.side00120,Group001.side00120_sound⟩
def t00121 : Card gx false := ⟨Group001.side00121,Group001.side00121_sound⟩
def t00122 : Card gx false := ⟨Group001.side00122,Group001.side00122_sound⟩
def t00123 : Card gx false := ⟨Group001.side00123,Group001.side00123_sound⟩
def t00124 : Card gx false := ⟨Group001.side00124,Group001.side00124_sound⟩
def t00125 : Card gx false := ⟨Group001.side00125,Group001.side00125_sound⟩
def t00126 : Card gx false := ⟨Group001.side00126,Group001.side00126_sound⟩
def t00127 : Card gx false := ⟨Group001.side00127,Group001.side00127_sound⟩
def t00128 : Card gx false := ⟨Group001.side00128,Group001.side00128_sound⟩
def t00129 : Card gx false := ⟨Group001.side00129,Group001.side00129_sound⟩
def t00130 : Card gx false := ⟨Group001.side00130,Group001.side00130_sound⟩
def t00131 : Card gx false := ⟨Group001.side00131,Group001.side00131_sound⟩
def t00132 : Card gx false := ⟨Group001.side00132,Group001.side00132_sound⟩
def t00133 : Card gx false := ⟨Group001.side00133,Group001.side00133_sound⟩
def t00134 : Card gx false := ⟨Group001.side00134,Group001.side00134_sound⟩
def t00135 : Card gx false := ⟨Group001.side00135,Group001.side00135_sound⟩
def t00136 : Card gx false := ⟨Group001.side00136,Group001.side00136_sound⟩
def t00137 : Card gx false := ⟨Group001.side00137,Group001.side00137_sound⟩
def t00138 : Card gx false := ⟨Group001.side00138,Group001.side00138_sound⟩
def t00139 : Card gx false := ⟨Group001.side00139,Group001.side00139_sound⟩
def t00140 : Card gx false := ⟨Group001.side00140,Group001.side00140_sound⟩
def t00141 : Card gx false := ⟨Group001.side00141,Group001.side00141_sound⟩
def t00142 : Card gx false := ⟨Group001.side00142,Group001.side00142_sound⟩
def t00143 : Card gx false := ⟨Group001.side00143,Group001.side00143_sound⟩
def t00144 : Card gx false := ⟨Group001.side00144,Group001.side00144_sound⟩
def t00145 : Card gx false := ⟨Group001.side00145,Group001.side00145_sound⟩
def t00146 : Card gx false := ⟨Group001.side00146,Group001.side00146_sound⟩
def t00147 : Card gx false := ⟨Group001.side00147,Group001.side00147_sound⟩
def t00148 : Card gx false := ⟨Group001.side00148,Group001.side00148_sound⟩
def t00149 : Card gx false := ⟨Group001.side00149,Group001.side00149_sound⟩
def t00150 : Card gy true := ⟨Group001.side00150,Group001.side00150_sound⟩
def t00151 : Card gy true := ⟨Group001.side00151,Group001.side00151_sound⟩
def t00152 : Card gx false := ⟨Group001.side00152,Group001.side00152_sound⟩
def t00153 : Card gx false := ⟨Group001.side00153,Group001.side00153_sound⟩
def t00154 : Card gx false := ⟨Group001.side00154,Group001.side00154_sound⟩
def t00155 : Card gy true := ⟨Group001.side00155,Group001.side00155_sound⟩
def t00156 : Card gx false := ⟨Group001.side00156,Group001.side00156_sound⟩
def t00157 : Card gy true := ⟨Group001.side00157,Group001.side00157_sound⟩
def t00158 : Card gx false := ⟨Group001.side00158,Group001.side00158_sound⟩
def t00159 : Card gx false := ⟨Group001.side00159,Group001.side00159_sound⟩
def t00160 : Card gx false := ⟨Group001.side00160,Group001.side00160_sound⟩
def t00161 : Card gx false := ⟨Group001.side00161,Group001.side00161_sound⟩
def t00162 : Card gx false := ⟨Group001.side00162,Group001.side00162_sound⟩
def t00163 : Card gx false := ⟨Group001.side00163,Group001.side00163_sound⟩
def t00164 : Card gx false := ⟨Group001.side00164,Group001.side00164_sound⟩
def t00165 : Card gx false := ⟨Group001.side00165,Group001.side00165_sound⟩
def t00166 : Card gx false := ⟨Group001.side00166,Group001.side00166_sound⟩
def t00167 : Card gx false := ⟨Group001.side00167,Group001.side00167_sound⟩
def t00168 : Card gx false := ⟨Group001.side00168,Group001.side00168_sound⟩
def t00169 : Card gx false := ⟨Group001.side00169,Group001.side00169_sound⟩
def t00170 : Card gx false := ⟨Group001.side00170,Group001.side00170_sound⟩
def t00171 : Card gx false := ⟨Group001.side00171,Group001.side00171_sound⟩
def t00172 : Card gx false := ⟨Group001.side00172,Group001.side00172_sound⟩
def t00173 : Card gx false := ⟨Group001.side00173,Group001.side00173_sound⟩
def t00174 : Card gx false := ⟨Group001.side00174,Group001.side00174_sound⟩
def t00175 : Card gx false := ⟨Group001.side00175,Group001.side00175_sound⟩
def t00176 : Card gx false := ⟨Group001.side00176,Group001.side00176_sound⟩
def t00177 : Card gx false := ⟨Group001.side00177,Group001.side00177_sound⟩
def t00178 : Card gx false := ⟨Group001.side00178,Group001.side00178_sound⟩
def t00179 : Card gx false := ⟨Group001.side00179,Group001.side00179_sound⟩
def t00180 : Card gx false := ⟨Group001.side00180,Group001.side00180_sound⟩
def t00181 : Card gx false := ⟨Group001.side00181,Group001.side00181_sound⟩
def t00182 : Card gx false := ⟨Group001.side00182,Group001.side00182_sound⟩
def t00183 : Card gx false := ⟨Group001.side00183,Group001.side00183_sound⟩
def t00184 : Card gx false := ⟨Group001.side00184,Group001.side00184_sound⟩
def t00185 : Card gx false := ⟨Group001.side00185,Group001.side00185_sound⟩
def t00186 : Card gy true := ⟨Group001.side00186,Group001.side00186_sound⟩
def t00187 : Card gy true := ⟨Group001.side00187,Group001.side00187_sound⟩
def t00188 : Card gx false := ⟨Group001.side00188,Group001.side00188_sound⟩
def t00189 : Card gx false := ⟨Group001.side00189,Group001.side00189_sound⟩
def t00190 : Card gx false := ⟨Group001.side00190,Group001.side00190_sound⟩
def t00191 : Card gx false := ⟨Group001.side00191,Group001.side00191_sound⟩
def t00192 : Card gx false := ⟨Group001.side00192,Group001.side00192_sound⟩
def t00193 : Card gx false := ⟨Group001.side00193,Group001.side00193_sound⟩
def t00194 : Card gx false := ⟨Group001.side00194,Group001.side00194_sound⟩
def t00195 : Card gx false := ⟨Group001.side00195,Group001.side00195_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 343000000000000000000000000
(.stop 23 t00000 t00001)
(.left false 250000000000000000000000000
(.stop 31 t00002 t00003)
(.stop 31 t00004 t00003)))
(.right false 343000000000000000000000000
(.stop 31 t00005 t00001)
(.right false 514500000000000000000000000
(.stop 31 t00005 t00006)
(.left false 750000000000000000000000000
(.stop 23 t00007 t00008)
(.stop 31 t00009 t00008)))))

theorem tree11_ok : Route.test 92 359 45708342923245 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 343000000000000000000000000
(.stop 23 t00000 t00010)
(.right false 514500000000000000000000000
(.stop 23 t00000 t00011)
(.stop 31 t00000 t00012)))
(.right false 343000000000000000000000000
(.stop 31 t00005 t00010)
(.right false 514500000000000000000000000
(.stop 31 t00005 t00011)
(.left false 750000000000000000000000000
(.stop 31 t00007 t00012)
(.stop 31 t00009 t00012)))))

theorem tree10_ok : Route.test 92 359 45708342923245 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1355000000000000000000000000
(.left false 250000000000000000000000000
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t00013 t00001)
(.stop 47 t00013 t00003))
(.left true 823437500000000000000000000
(.stop 31 t00014 t00015)
(.stop 31 t00016 t00015)))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t00017 t00001)
(.left false 375000000000000000000000000
(.stop 31 t00018 t00003)
(.right false 514500000000000000000000000
(.stop 31 t00019 t00006)
(.stop 31 t00019 t00008))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.stop 23 t00020 t00001)
(.stop 31 t00020 t00003))
(.left false 375000000000000000000000000
(.stop 23 t00021 t00015)
(.stop 31 t00022 t00015)))))
(.left true 2873750000000000000000000000
(.left false 250000000000000000000000000
(.left true 2038437500000000000000000000
(.stop 31 t00023 t00015)
(.left false 125000000000000000000000000
(.stop 23 t00024 t00015)
(.stop 23 t00025 t00015)))
(.left true 2038437500000000000000000000
(.left false 375000000000000000000000000
(.stop 23 t00026 t00015)
(.stop 23 t00027 t00015))
(.left false 375000000000000000000000000
(.stop 23 t00028 t00015)
(.stop 31 t00029 t00015))))
(.left false 250000000000000000000000000
(.left true 3860937500000000000000000000
(.left false 125000000000000000000000000
(.stop 31 t00030 t00015)
(.left true 3348359375000000000000000000
(.stop 23 t00031 t00015)
(.stop 23 t00032 t00015)))
(.left false 125000000000000000000000000
(.left true 4411484375000000000000000000
(.stop 23 t00033 t00015)
(.stop 23 t00034 t00015))
(.left true 4411484375000000000000000000
(.stop 23 t00035 t00015)
(.stop 23 t00036 t00015))))
(.left true 3860937500000000000000000000
(.left false 375000000000000000000000000
(.left true 3348359375000000000000000000
(.stop 23 t00037 t00015)
(.stop 23 t00038 t00015))
(.left true 3348359375000000000000000000
(.stop 23 t00039 t00015)
(.stop 23 t00040 t00015)))
(.left false 375000000000000000000000000
(.left true 4411484375000000000000000000
(.stop 23 t00041 t00015)
(.stop 23 t00042 t00015))
(.left true 4411484375000000000000000000
(.left false 437500000000000000000000000
(.stop 23 t00043 t00015)
(.stop 23 t00044 t00015))
(.left false 437500000000000000000000000
(.stop 23 t00045 t00015)
(.stop 23 t00046 t00015))))))))
(.left true 1355000000000000000000000000
(.left false 750000000000000000000000000
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t00047 t00001)
(.right false 514500000000000000000000000
(.stop 31 t00047 t00006)
(.left false 625000000000000000000000000
(.stop 31 t00048 t00008)
(.stop 31 t00049 t00008))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t00050 t00001)
(.left false 625000000000000000000000000
(.stop 31 t00051 t00003)
(.stop 31 t00052 t00003)))
(.left false 625000000000000000000000000
(.stop 31 t00053 t00015)
(.stop 31 t00054 t00015))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t00055 t00001)
(.right false 514500000000000000000000000
(.stop 31 t00055 t00006)
(.stop 31 t00055 t00008)))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.stop 31 t00056 t00001)
(.stop 31 t00057 t00001))
(.left true 823437500000000000000000000
(.right false 514500000000000000000000000
(.stop 31 t00056 t00006)
(.stop 31 t00056 t00008))
(.left false 875000000000000000000000000
(.stop 31 t00058 t00003)
(.stop 31 t00059 t00003))))))
(.left false 750000000000000000000000000
(.left true 2873750000000000000000000000
(.left true 2038437500000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t00060 t00015)
(.stop 31 t00061 t00015))
(.left false 625000000000000000000000000
(.left true 2437109375000000000000000000
(.stop 23 t00062 t00015)
(.stop 23 t00063 t00015))
(.left true 2437109375000000000000000000
(.stop 23 t00064 t00015)
(.stop 23 t00065 t00015))))
(.left true 3860937500000000000000000000
(.left false 625000000000000000000000000
(.left true 3348359375000000000000000000
(.stop 23 t00066 t00015)
(.left false 562500000000000000000000000
(.stop 23 t00067 t00015)
(.stop 23 t00068 t00015)))
(.left true 3348359375000000000000000000
(.stop 31 t00069 t00015)
(.left false 687500000000000000000000000
(.stop 23 t00070 t00015)
(.stop 31 t00071 t00015))))
(.left false 625000000000000000000000000
(.left true 4411484375000000000000000000
(.left false 562500000000000000000000000
(.stop 23 t00072 t00015)
(.stop 31 t00073 t00015))
(.left false 562500000000000000000000000
(.left true 4700996093750000000000000000
(.stop 23 t00074 t00015)
(.stop 23 t00075 t00015))
(.left true 4700996093750000000000000000
(.stop 23 t00076 t00015)
(.stop 23 t00077 t00015))))
(.left true 4411484375000000000000000000
(.left false 687500000000000000000000000
(.left true 4131464843750000000000000000
(.stop 23 t00078 t00015)
(.stop 23 t00079 t00015))
(.left true 4131464843750000000000000000
(.stop 23 t00080 t00015)
(.stop 23 t00081 t00015)))
(.left false 687500000000000000000000000
(.left true 4700996093750000000000000000
(.stop 23 t00082 t00015)
(.stop 23 t00083 t00015))
(.left true 4700996093750000000000000000
(.right false 343000000000000000000000000
(.stop 23 t00084 t00001)
(.stop 23 t00084 t00003))
(.right false 343000000000000000000000000
(.stop 23 t00085 t00001)
(.stop 23 t00085 t00003))))))))
(.left true 2873750000000000000000000000
(.left true 2038437500000000000000000000
(.left false 875000000000000000000000000
(.stop 31 t00086 t00015)
(.right false 343000000000000000000000000
(.stop 31 t00087 t00001)
(.stop 31 t00087 t00003)))
(.left false 875000000000000000000000000
(.left true 2437109375000000000000000000
(.stop 23 t00088 t00015)
(.stop 23 t00089 t00015))
(.left true 2437109375000000000000000000
(.stop 23 t00090 t00015)
(.stop 31 t00091 t00015))))
(.left true 3860937500000000000000000000
(.left false 875000000000000000000000000
(.left true 3348359375000000000000000000
(.left false 812500000000000000000000000
(.stop 23 t00092 t00015)
(.stop 23 t00093 t00015))
(.left false 812500000000000000000000000
(.left true 3599902343750000000000000000
(.stop 23 t00094 t00015)
(.stop 23 t00095 t00015))
(.left true 3599902343750000000000000000
(.stop 23 t00096 t00015)
(.stop 23 t00097 t00015))))
(.left true 3348359375000000000000000000
(.left false 937500000000000000000000000
(.stop 31 t00098 t00015)
(.right false 343000000000000000000000000
(.stop 23 t00099 t00001)
(.stop 31 t00099 t00003)))
(.left false 937500000000000000000000000
(.left true 3599902343750000000000000000
(.stop 23 t00100 t00015)
(.right false 343000000000000000000000000
(.stop 23 t00101 t00001)
(.stop 23 t00101 t00003)))
(.left true 3599902343750000000000000000
(.stop 31 t00102 t00015)
(.right false 343000000000000000000000000
(.stop 23 t00103 t00001)
(.stop 31 t00103 t00003))))))
(.left false 875000000000000000000000000
(.left true 4411484375000000000000000000
(.left false 812500000000000000000000000
(.left true 4131464843750000000000000000
(.stop 23 t00104 t00015)
(.right false 343000000000000000000000000
(.stop 23 t00105 t00001)
(.stop 23 t00105 t00003)))
(.left true 4131464843750000000000000000
(.right false 343000000000000000000000000
(.stop 23 t00106 t00001)
(.stop 23 t00106 t00003))
(.right false 343000000000000000000000000
(.stop 23 t00107 t00001)
(.stop 31 t00107 t00003))))
(.left false 812500000000000000000000000
(.left true 4700996093750000000000000000
(.right false 343000000000000000000000000
(.stop 23 t00108 t00001)
(.stop 23 t00108 t00003))
(.right false 343000000000000000000000000
(.stop 31 t00109 t00001)
(.left false 781250000000000000000000000
(.stop 23 t00110 t00003)
(.stop 23 t00111 t00003))))
(.left true 4700996093750000000000000000
(.right false 343000000000000000000000000
(.left false 843750000000000000000000000
(.stop 23 t00112 t00001)
(.stop 23 t00113 t00001))
(.left false 843750000000000000000000000
(.stop 23 t00112 t00003)
(.stop 23 t00113 t00003)))
(.right false 343000000000000000000000000
(.left false 843750000000000000000000000
(.stop 23 t00114 t00001)
(.stop 23 t00115 t00001))
(.left false 843750000000000000000000000
(.stop 23 t00114 t00003)
(.left true 4849311523437500000000000000
(.stop 23 t00116 t00003)
(.stop 23 t00117 t00003)))))))
(.left true 4411484375000000000000000000
(.left false 937500000000000000000000000
(.left true 4131464843750000000000000000
(.right false 343000000000000000000000000
(.stop 23 t00118 t00001)
(.stop 31 t00118 t00003))
(.right false 343000000000000000000000000
(.left false 906250000000000000000000000
(.stop 23 t00119 t00001)
(.stop 23 t00120 t00001))
(.left false 906250000000000000000000000
(.stop 23 t00119 t00003)
(.stop 31 t00120 t00003))))
(.left true 4131464843750000000000000000
(.right false 343000000000000000000000000
(.left false 968750000000000000000000000
(.stop 23 t00121 t00001)
(.stop 23 t00122 t00001))
(.left false 968750000000000000000000000
(.stop 23 t00121 t00003)
(.stop 31 t00122 t00003)))
(.right false 343000000000000000000000000
(.left false 968750000000000000000000000
(.stop 31 t00123 t00001)
(.left true 4270288085937500000000000000
(.stop 23 t00124 t00001)
(.stop 23 t00125 t00001)))
(.left false 968750000000000000000000000
(.stop 47 t00123 t00003)
(.left true 4270288085937500000000000000
(.stop 23 t00124 t00003)
(.stop 31 t00125 t00003))))))
(.left false 937500000000000000000000000
(.left true 4700996093750000000000000000
(.right false 343000000000000000000000000
(.left false 906250000000000000000000000
(.stop 23 t00126 t00001)
(.left true 4555053710937500000000000000
(.stop 23 t00127 t00001)
(.stop 23 t00128 t00001)))
(.left false 906250000000000000000000000
(.stop 31 t00126 t00003)
(.left true 4555053710937500000000000000
(.stop 23 t00127 t00003)
(.stop 23 t00128 t00003))))
(.right false 343000000000000000000000000
(.left false 906250000000000000000000000
(.left true 4849311523437500000000000000
(.stop 23 t00129 t00001)
(.stop 23 t00130 t00001))
(.left true 4849311523437500000000000000
(.stop 23 t00131 t00001)
(.stop 31 t00132 t00001)))
(.left false 906250000000000000000000000
(.left true 4849311523437500000000000000
(.stop 23 t00129 t00003)
(.stop 23 t00130 t00003))
(.left true 4849311523437500000000000000
(.stop 31 t00131 t00003)
(.right false 514500000000000000000000000
(.stop 23 t00132 t00006)
(.stop 23 t00132 t00008))))))
(.left true 4700996093750000000000000000
(.right false 343000000000000000000000000
(.left false 968750000000000000000000000
(.left true 4555053710937500000000000000
(.stop 23 t00133 t00001)
(.stop 31 t00134 t00001))
(.left true 4555053710937500000000000000
(.stop 31 t00135 t00001)
(.left false 984375000000000000000000000
(.stop 23 t00136 t00001)
(.stop 31 t00137 t00001))))
(.left false 968750000000000000000000000
(.left true 4555053710937500000000000000
(.stop 31 t00133 t00003)
(.right false 514500000000000000000000000
(.stop 23 t00134 t00006)
(.stop 23 t00134 t00008)))
(.left true 4555053710937500000000000000
(.right false 514500000000000000000000000
(.stop 31 t00135 t00006)
(.stop 31 t00135 t00008))
(.right false 514500000000000000000000000
(.stop 47 t00138 t00006)
(.stop 47 t00138 t00008)))))
(.right false 343000000000000000000000000
(.left false 968750000000000000000000000
(.left true 4849311523437500000000000000
(.left false 953125000000000000000000000
(.stop 23 t00139 t00001)
(.stop 23 t00140 t00001))
(.left false 953125000000000000000000000
(.stop 23 t00141 t00001)
(.stop 31 t00142 t00001)))
(.left true 4849311523437500000000000000
(.left false 984375000000000000000000000
(.stop 31 t00143 t00001)
(.left true 4774857177734375000000000000
(.stop 31 t00144 t00001)
(.stop 31 t00145 t00001)))
(.left false 984375000000000000000000000
(.left true 4924359130859375000000000000
(.stop 31 t00146 t00001)
(.stop 31 t00147 t00001))
(.left true 4924359130859375000000000000
(.stop 47 t00148 t00001)
(.right false 171500000000000000000000000
(.stop 31 t00149 t00150)
(.stop 31 t00149 t00151))))))
(.left false 968750000000000000000000000
(.left true 4849311523437500000000000000
(.right false 514500000000000000000000000
(.stop 31 t00152 t00006)
(.stop 31 t00152 t00008))
(.right false 514500000000000000000000000
(.left false 953125000000000000000000000
(.stop 23 t00141 t00006)
(.stop 23 t00142 t00006))
(.left false 953125000000000000000000000
(.stop 23 t00141 t00008)
(.stop 31 t00142 t00008))))
(.left true 4849311523437500000000000000
(.right false 514500000000000000000000000
(.left false 984375000000000000000000000
(.stop 31 t00143 t00006)
(.stop 31 t00153 t00006))
(.left false 984375000000000000000000000
(.stop 31 t00143 t00008)
(.stop 47 t00153 t00008)))
(.right false 514500000000000000000000000
(.left false 984375000000000000000000000
(.stop 31 t00154 t00006)
(.left true 4924359130859375000000000000
(.stop 31 t00148 t00006)
(.stop 31 t00149 t00006)))
(.left false 984375000000000000000000000
(.stop 47 t00154 t00008)
(.left true 4924359130859375000000000000
(.stop 31 t00148 t00008)
(.stop 31 t00149 t00008))))))))))))))))

theorem tree01_ok : Route.test 92 359 45708342923245 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1355000000000000000000000000
(.left false 250000000000000000000000000
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t00013 t00010)
(.right false 514500000000000000000000000
(.stop 31 t00013 t00011)
(.stop 31 t00013 t00012)))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.stop 31 t00014 t00010)
(.stop 23 t00016 t00010))
(.left true 823437500000000000000000000
(.stop 31 t00014 t00155)
(.stop 31 t00016 t00155))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t00017 t00010)
(.right false 514500000000000000000000000
(.stop 31 t00017 t00011)
(.left false 375000000000000000000000000
(.stop 31 t00018 t00012)
(.stop 31 t00019 t00012))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.stop 31 t00020 t00010)
(.stop 23 t00156 t00010))
(.left true 823437500000000000000000000
(.stop 31 t00020 t00155)
(.stop 31 t00156 t00155)))))
(.left true 2873750000000000000000000000
(.left false 250000000000000000000000000
(.left true 2038437500000000000000000000
(.right false 343000000000000000000000000
(.stop 23 t00023 t00010)
(.stop 31 t00023 t00155))
(.left false 125000000000000000000000000
(.stop 31 t00024 t00157)
(.stop 31 t00025 t00157)))
(.left true 2038437500000000000000000000
(.left false 375000000000000000000000000
(.stop 23 t00026 t00157)
(.stop 31 t00027 t00157))
(.left false 375000000000000000000000000
(.stop 31 t00028 t00157)
(.left true 2437109375000000000000000000
(.stop 23 t00158 t00157)
(.stop 23 t00159 t00157)))))
(.left false 250000000000000000000000000
(.left true 3860937500000000000000000000
(.left false 125000000000000000000000000
(.left true 3348359375000000000000000000
(.stop 23 t00160 t00157)
(.stop 23 t00161 t00157))
(.left true 3348359375000000000000000000
(.stop 23 t00031 t00157)
(.stop 23 t00032 t00157)))
(.left false 125000000000000000000000000
(.left true 4411484375000000000000000000
(.stop 23 t00033 t00157)
(.stop 23 t00034 t00157))
(.left true 4411484375000000000000000000
(.stop 23 t00035 t00157)
(.stop 23 t00036 t00157))))
(.left true 3860937500000000000000000000
(.left false 375000000000000000000000000
(.left true 3348359375000000000000000000
(.stop 23 t00037 t00157)
(.stop 23 t00038 t00157))
(.left true 3348359375000000000000000000
(.stop 23 t00039 t00157)
(.right false 343000000000000000000000000
(.stop 23 t00040 t00010)
(.stop 23 t00040 t00155))))
(.left false 375000000000000000000000000
(.left true 4411484375000000000000000000
(.right false 343000000000000000000000000
(.stop 23 t00041 t00010)
(.stop 23 t00041 t00155))
(.right false 343000000000000000000000000
(.stop 23 t00042 t00010)
(.stop 23 t00042 t00155)))
(.left true 4411484375000000000000000000
(.right false 343000000000000000000000000
(.stop 23 t00162 t00010)
(.stop 23 t00162 t00155))
(.right false 343000000000000000000000000
(.left false 437500000000000000000000000
(.stop 23 t00045 t00010)
(.stop 23 t00046 t00010))
(.stop 23 t00163 t00155))))))))
(.left true 1355000000000000000000000000
(.left false 750000000000000000000000000
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t00047 t00010)
(.right false 514500000000000000000000000
(.stop 31 t00047 t00011)
(.stop 31 t00047 t00012)))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.stop 31 t00050 t00010)
(.stop 31 t00164 t00010))
(.left true 823437500000000000000000000
(.left false 625000000000000000000000000
(.stop 31 t00051 t00155)
(.stop 31 t00052 t00155))
(.left false 625000000000000000000000000
(.stop 23 t00053 t00155)
(.stop 31 t00054 t00155)))))
(.right false 343000000000000000000000000
(.left true 443750000000000000000000000
(.stop 31 t00055 t00010)
(.left true 823437500000000000000000000
(.stop 31 t00056 t00010)
(.stop 31 t00057 t00010)))
(.left true 443750000000000000000000000
(.right false 514500000000000000000000000
(.stop 31 t00055 t00011)
(.stop 31 t00055 t00012))
(.left true 823437500000000000000000000
(.right false 514500000000000000000000000
(.stop 31 t00056 t00011)
(.stop 31 t00056 t00012))
(.left false 875000000000000000000000000
(.stop 31 t00058 t00155)
(.stop 31 t00059 t00155))))))
(.left false 750000000000000000000000000
(.left true 2873750000000000000000000000
(.left true 2038437500000000000000000000
(.left false 625000000000000000000000000
(.stop 31 t00060 t00157)
(.right false 343000000000000000000000000
(.stop 23 t00061 t00010)
(.stop 23 t00061 t00155)))
(.left false 625000000000000000000000000
(.left true 2437109375000000000000000000
(.stop 23 t00062 t00157)
(.stop 23 t00063 t00157))
(.left true 2437109375000000000000000000
(.stop 23 t00064 t00157)
(.stop 23 t00065 t00157))))
(.left true 3860937500000000000000000000
(.left false 625000000000000000000000000
(.left true 3348359375000000000000000000
(.stop 23 t00066 t00157)
(.right false 343000000000000000000000000
(.stop 23 t00165 t00010)
(.stop 23 t00165 t00155)))
(.left true 3348359375000000000000000000
(.right false 343000000000000000000000000
(.stop 23 t00069 t00010)
(.stop 23 t00069 t00155))
(.right false 343000000000000000000000000
(.left false 687500000000000000000000000
(.stop 23 t00070 t00010)
(.stop 23 t00071 t00010))
(.stop 23 t00166 t00155))))
(.left false 625000000000000000000000000
(.left true 4411484375000000000000000000
(.right false 343000000000000000000000000
(.left false 562500000000000000000000000
(.stop 23 t00072 t00010)
(.stop 23 t00073 t00010))
(.stop 23 t00167 t00155))
(.right false 343000000000000000000000000
(.left false 562500000000000000000000000
(.stop 23 t00168 t00010)
(.stop 23 t00169 t00010))
(.left false 562500000000000000000000000
(.stop 15 t00168 t00155)
(.stop 23 t00169 t00155))))
(.left true 4411484375000000000000000000
(.left false 687500000000000000000000000
(.right false 343000000000000000000000000
(.stop 23 t00170 t00010)
(.stop 23 t00170 t00155))
(.right false 343000000000000000000000000
(.left true 4131464843750000000000000000
(.stop 23 t00080 t00010)
(.stop 23 t00081 t00010))
(.stop 23 t00171 t00155)))
(.left false 687500000000000000000000000
(.right false 343000000000000000000000000
(.left true 4700996093750000000000000000
(.stop 23 t00082 t00010)
(.stop 23 t00083 t00010))
(.stop 23 t00172 t00155))
(.right false 343000000000000000000000000
(.left true 4700996093750000000000000000
(.stop 23 t00084 t00010)
(.stop 23 t00085 t00010))
(.stop 23 t00173 t00155)))))))
(.left true 2873750000000000000000000000
(.left true 2038437500000000000000000000
(.left false 875000000000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t00086 t00010)
(.stop 31 t00086 t00155))
(.right false 343000000000000000000000000
(.stop 31 t00087 t00010)
(.stop 31 t00087 t00155)))
(.left false 875000000000000000000000000
(.left true 2437109375000000000000000000
(.stop 23 t00088 t00157)
(.stop 47 t00089 t00157))
(.right false 343000000000000000000000000
(.left true 2437109375000000000000000000
(.stop 23 t00090 t00010)
(.stop 31 t00091 t00010))
(.left true 2437109375000000000000000000
(.stop 23 t00090 t00155)
(.stop 23 t00091 t00155)))))
(.left true 3860937500000000000000000000
(.left false 875000000000000000000000000
(.left true 3348359375000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t00174 t00010)
(.stop 23 t00174 t00155))
(.right false 343000000000000000000000000
(.left false 812500000000000000000000000
(.stop 23 t00175 t00010)
(.stop 31 t00176 t00010))
(.left false 812500000000000000000000000
(.stop 23 t00175 t00155)
(.stop 23 t00176 t00155))))
(.left true 3348359375000000000000000000
(.right false 343000000000000000000000000
(.left false 937500000000000000000000000
(.stop 23 t00098 t00010)
(.stop 31 t00099 t00010))
(.left false 937500000000000000000000000
(.stop 23 t00098 t00155)
(.stop 23 t00099 t00155)))
(.left false 937500000000000000000000000
(.right false 343000000000000000000000000
(.left true 3599902343750000000000000000
(.stop 23 t00100 t00010)
(.stop 23 t00101 t00010))
(.stop 31 t00177 t00155))
(.right false 343000000000000000000000000
(.left true 3599902343750000000000000000
(.stop 23 t00102 t00010)
(.stop 31 t00103 t00010))
(.stop 47 t00178 t00155)))))
(.left false 875000000000000000000000000
(.left true 4411484375000000000000000000
(.left false 812500000000000000000000000
(.right false 343000000000000000000000000
(.left true 4131464843750000000000000000
(.stop 23 t00104 t00010)
(.stop 23 t00105 t00010))
(.stop 23 t00179 t00155))
(.right false 343000000000000000000000000
(.left true 4131464843750000000000000000
(.stop 23 t00106 t00010)
(.stop 31 t00107 t00010))
(.left true 4131464843750000000000000000
(.stop 23 t00106 t00155)
(.stop 23 t00107 t00155))))
(.left false 812500000000000000000000000
(.right false 343000000000000000000000000
(.left true 4700996093750000000000000000
(.stop 23 t00108 t00010)
(.left false 781250000000000000000000000
(.stop 23 t00110 t00010)
(.stop 23 t00111 t00010)))
(.left true 4700996093750000000000000000
(.stop 23 t00108 t00155)
(.stop 23 t00109 t00155)))
(.left true 4700996093750000000000000000
(.right false 343000000000000000000000000
(.left false 843750000000000000000000000
(.stop 23 t00112 t00010)
(.stop 23 t00113 t00010))
(.stop 23 t00180 t00155))
(.right false 343000000000000000000000000
(.left false 843750000000000000000000000
(.stop 23 t00114 t00010)
(.left true 4849311523437500000000000000
(.stop 23 t00116 t00010)
(.stop 23 t00117 t00010)))
(.stop 23 t00181 t00155)))))
(.left true 4411484375000000000000000000
(.left false 937500000000000000000000000
(.right false 343000000000000000000000000
(.left true 4131464843750000000000000000
(.stop 31 t00118 t00010)
(.left false 906250000000000000000000000
(.stop 23 t00119 t00010)
(.stop 31 t00120 t00010)))
(.left true 4131464843750000000000000000
(.stop 23 t00118 t00155)
(.stop 23 t00182 t00155)))
(.right false 343000000000000000000000000
(.left true 4131464843750000000000000000
(.left false 968750000000000000000000000
(.stop 23 t00121 t00010)
(.stop 31 t00122 t00010))
(.left false 968750000000000000000000000
(.stop 47 t00123 t00010)
(.left true 4270288085937500000000000000
(.stop 23 t00124 t00010)
(.stop 31 t00125 t00010))))
(.left true 4131464843750000000000000000
(.stop 23 t00183 t00155)
(.stop 31 t00184 t00155))))
(.left false 937500000000000000000000000
(.left true 4700996093750000000000000000
(.right false 343000000000000000000000000
(.left false 906250000000000000000000000
(.stop 31 t00126 t00010)
(.left true 4555053710937500000000000000
(.stop 23 t00127 t00010)
(.stop 23 t00128 t00010)))
(.stop 23 t00185 t00155))
(.right false 343000000000000000000000000
(.left false 906250000000000000000000000
(.left true 4849311523437500000000000000
(.stop 23 t00129 t00010)
(.stop 23 t00130 t00010))
(.left true 4849311523437500000000000000
(.stop 31 t00131 t00010)
(.right false 171500000000000000000000000
(.stop 23 t00132 t00186)
(.stop 23 t00132 t00187))))
(.stop 23 t00188 t00155)))
(.left true 4700996093750000000000000000
(.right false 343000000000000000000000000
(.left false 968750000000000000000000000
(.left true 4555053710937500000000000000
(.stop 31 t00133 t00010)
(.stop 47 t00134 t00010))
(.left true 4555053710937500000000000000
(.right false 171500000000000000000000000
(.stop 31 t00135 t00186)
(.stop 23 t00135 t00187))
(.right false 171500000000000000000000000
(.left false 984375000000000000000000000
(.stop 23 t00136 t00186)
(.stop 31 t00137 t00186))
(.stop 23 t00138 t00187))))
(.left false 968750000000000000000000000
(.stop 23 t00189 t00155)
(.stop 23 t00190 t00155)))
(.right false 343000000000000000000000000
(.left false 968750000000000000000000000
(.left true 4849311523437500000000000000
(.right false 171500000000000000000000000
(.stop 31 t00152 t00186)
(.stop 23 t00152 t00187))
(.right false 171500000000000000000000000
(.left false 953125000000000000000000000
(.stop 23 t00141 t00186)
(.stop 31 t00142 t00186))
(.stop 23 t00191 t00187)))
(.left true 4849311523437500000000000000
(.right false 171500000000000000000000000
(.left false 984375000000000000000000000
(.stop 31 t00143 t00186)
(.stop 47 t00153 t00186))
(.stop 23 t00192 t00187))
(.left false 984375000000000000000000000
(.right false 171500000000000000000000000
(.stop 47 t00154 t00186)
(.stop 23 t00154 t00187))
(.right false 171500000000000000000000000
(.left true 4924359130859375000000000000
(.stop 31 t00148 t00186)
(.stop 31 t00149 t00186))
(.stop 23 t00193 t00187)))))
(.left false 968750000000000000000000000
(.stop 23 t00194 t00155)
(.stop 23 t00195 t00155))))))))))))

theorem tree00_ok : Route.test 92 359 45708342923245 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R038
