import Subthree.CheckedTree
import Subthree.Sides.Part002
import Subthree.Sides.Part036
import Subthree.Sides.Part037
import Subthree.Sides.Part038
import Subthree.Sides.Part039
import Subthree.Sides.Part040
import Subthree.Sides.Part041
import Subthree.Sides.Part042

/-! All 166 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R004
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : SoloRow := ⟨565,55,99371321,68029598374747⟩
theorem member : row ∈ solo := by decide +kernel
def gx : Grid := ⟨565,145,55,0⟩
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

def t01014 : Card gx false := ⟨Group036.side01014,Group036.side01014_sound⟩
def t00197 : Card gy true := ⟨Group002.side00197,Group002.side00197_sound⟩
def t01015 : Card gx false := ⟨Group036.side01015,Group036.side01015_sound⟩
def t01016 : Card gx false := ⟨Group036.side01016,Group036.side01016_sound⟩
def t01017 : Card gx false := ⟨Group036.side01017,Group036.side01017_sound⟩
def t01018 : Card gx false := ⟨Group036.side01018,Group036.side01018_sound⟩
def t01019 : Card gx false := ⟨Group036.side01019,Group036.side01019_sound⟩
def t01020 : Card gx false := ⟨Group036.side01020,Group036.side01020_sound⟩
def t01021 : Card gx false := ⟨Group036.side01021,Group036.side01021_sound⟩
def t01022 : Card gx false := ⟨Group036.side01022,Group036.side01022_sound⟩
def t01023 : Card gx false := ⟨Group036.side01023,Group036.side01023_sound⟩
def t01024 : Card gx false := ⟨Group036.side01024,Group036.side01024_sound⟩
def t01025 : Card gx false := ⟨Group036.side01025,Group036.side01025_sound⟩
def t01026 : Card gx false := ⟨Group036.side01026,Group036.side01026_sound⟩
def t01027 : Card gx false := ⟨Group036.side01027,Group036.side01027_sound⟩
def t01028 : Card gx false := ⟨Group036.side01028,Group036.side01028_sound⟩
def t01029 : Card gx false := ⟨Group036.side01029,Group036.side01029_sound⟩
def t01030 : Card gx false := ⟨Group036.side01030,Group036.side01030_sound⟩
def t01031 : Card gx false := ⟨Group036.side01031,Group036.side01031_sound⟩
def t01032 : Card gx false := ⟨Group036.side01032,Group036.side01032_sound⟩
def t01033 : Card gx false := ⟨Group037.side01033,Group037.side01033_sound⟩
def t01034 : Card gx false := ⟨Group037.side01034,Group037.side01034_sound⟩
def t01035 : Card gx false := ⟨Group037.side01035,Group037.side01035_sound⟩
def t01036 : Card gx false := ⟨Group037.side01036,Group037.side01036_sound⟩
def t01037 : Card gx false := ⟨Group037.side01037,Group037.side01037_sound⟩
def t01038 : Card gx false := ⟨Group037.side01038,Group037.side01038_sound⟩
def t01039 : Card gx false := ⟨Group037.side01039,Group037.side01039_sound⟩
def t01040 : Card gx false := ⟨Group037.side01040,Group037.side01040_sound⟩
def t01041 : Card gx false := ⟨Group037.side01041,Group037.side01041_sound⟩
def t01042 : Card gx false := ⟨Group037.side01042,Group037.side01042_sound⟩
def t01043 : Card gx false := ⟨Group037.side01043,Group037.side01043_sound⟩
def t01044 : Card gx false := ⟨Group037.side01044,Group037.side01044_sound⟩
def t01045 : Card gx false := ⟨Group037.side01045,Group037.side01045_sound⟩
def t01046 : Card gx false := ⟨Group037.side01046,Group037.side01046_sound⟩
def t01047 : Card gx false := ⟨Group037.side01047,Group037.side01047_sound⟩
def t01048 : Card gx false := ⟨Group037.side01048,Group037.side01048_sound⟩
def t01049 : Card gx false := ⟨Group037.side01049,Group037.side01049_sound⟩
def t01050 : Card gx false := ⟨Group037.side01050,Group037.side01050_sound⟩
def t01051 : Card gx false := ⟨Group037.side01051,Group037.side01051_sound⟩
def t01052 : Card gx false := ⟨Group037.side01052,Group037.side01052_sound⟩
def t01053 : Card gx false := ⟨Group037.side01053,Group037.side01053_sound⟩
def t01054 : Card gx false := ⟨Group037.side01054,Group037.side01054_sound⟩
def t01055 : Card gx false := ⟨Group037.side01055,Group037.side01055_sound⟩
def t01056 : Card gx false := ⟨Group037.side01056,Group037.side01056_sound⟩
def t01057 : Card gx false := ⟨Group037.side01057,Group037.side01057_sound⟩
def t01058 : Card gx false := ⟨Group037.side01058,Group037.side01058_sound⟩
def t01059 : Card gx false := ⟨Group037.side01059,Group037.side01059_sound⟩
def t01060 : Card gx false := ⟨Group037.side01060,Group037.side01060_sound⟩
def t01061 : Card gx false := ⟨Group037.side01061,Group037.side01061_sound⟩
def t01062 : Card gx false := ⟨Group037.side01062,Group037.side01062_sound⟩
def t01063 : Card gx false := ⟨Group037.side01063,Group037.side01063_sound⟩
def t01064 : Card gx false := ⟨Group038.side01064,Group038.side01064_sound⟩
def t01065 : Card gx false := ⟨Group038.side01065,Group038.side01065_sound⟩
def t01066 : Card gx false := ⟨Group038.side01066,Group038.side01066_sound⟩
def t01067 : Card gx false := ⟨Group038.side01067,Group038.side01067_sound⟩
def t01068 : Card gx false := ⟨Group038.side01068,Group038.side01068_sound⟩
def t01069 : Card gx false := ⟨Group038.side01069,Group038.side01069_sound⟩
def t01070 : Card gx false := ⟨Group038.side01070,Group038.side01070_sound⟩
def t01071 : Card gx false := ⟨Group038.side01071,Group038.side01071_sound⟩
def t01072 : Card gx false := ⟨Group038.side01072,Group038.side01072_sound⟩
def t01073 : Card gx false := ⟨Group038.side01073,Group038.side01073_sound⟩
def t01074 : Card gx false := ⟨Group038.side01074,Group038.side01074_sound⟩
def t01075 : Card gx false := ⟨Group038.side01075,Group038.side01075_sound⟩
def t01076 : Card gx false := ⟨Group038.side01076,Group038.side01076_sound⟩
def t01077 : Card gx false := ⟨Group038.side01077,Group038.side01077_sound⟩
def t01078 : Card gx false := ⟨Group038.side01078,Group038.side01078_sound⟩
def t01079 : Card gx false := ⟨Group038.side01079,Group038.side01079_sound⟩
def t01080 : Card gx false := ⟨Group038.side01080,Group038.side01080_sound⟩
def t01081 : Card gx false := ⟨Group038.side01081,Group038.side01081_sound⟩
def t01082 : Card gx false := ⟨Group038.side01082,Group038.side01082_sound⟩
def t01083 : Card gx false := ⟨Group038.side01083,Group038.side01083_sound⟩
def t01084 : Card gx false := ⟨Group038.side01084,Group038.side01084_sound⟩
def t01085 : Card gx false := ⟨Group038.side01085,Group038.side01085_sound⟩
def t01086 : Card gx false := ⟨Group038.side01086,Group038.side01086_sound⟩
def t01087 : Card gx false := ⟨Group038.side01087,Group038.side01087_sound⟩
def t01088 : Card gx false := ⟨Group039.side01088,Group039.side01088_sound⟩
def t01089 : Card gx false := ⟨Group039.side01089,Group039.side01089_sound⟩
def t01090 : Card gx false := ⟨Group039.side01090,Group039.side01090_sound⟩
def t01091 : Card gx false := ⟨Group039.side01091,Group039.side01091_sound⟩
def t01092 : Card gx false := ⟨Group039.side01092,Group039.side01092_sound⟩
def t01093 : Card gx false := ⟨Group039.side01093,Group039.side01093_sound⟩
def t01094 : Card gx false := ⟨Group039.side01094,Group039.side01094_sound⟩
def t01095 : Card gx false := ⟨Group039.side01095,Group039.side01095_sound⟩
def t01096 : Card gx false := ⟨Group039.side01096,Group039.side01096_sound⟩
def t01097 : Card gx false := ⟨Group039.side01097,Group039.side01097_sound⟩
def t01098 : Card gx false := ⟨Group039.side01098,Group039.side01098_sound⟩
def t01099 : Card gx false := ⟨Group039.side01099,Group039.side01099_sound⟩
def t01100 : Card gx false := ⟨Group039.side01100,Group039.side01100_sound⟩
def t01101 : Card gx false := ⟨Group039.side01101,Group039.side01101_sound⟩
def t01102 : Card gx false := ⟨Group039.side01102,Group039.side01102_sound⟩
def t01103 : Card gx false := ⟨Group039.side01103,Group039.side01103_sound⟩
def t01104 : Card gx false := ⟨Group039.side01104,Group039.side01104_sound⟩
def t01105 : Card gx false := ⟨Group039.side01105,Group039.side01105_sound⟩
def t01106 : Card gx false := ⟨Group039.side01106,Group039.side01106_sound⟩
def t01107 : Card gx false := ⟨Group039.side01107,Group039.side01107_sound⟩
def t01108 : Card gx false := ⟨Group040.side01108,Group040.side01108_sound⟩
def t01109 : Card gx false := ⟨Group040.side01109,Group040.side01109_sound⟩
def t01110 : Card gx false := ⟨Group040.side01110,Group040.side01110_sound⟩
def t01111 : Card gx false := ⟨Group040.side01111,Group040.side01111_sound⟩
def t01112 : Card gx false := ⟨Group040.side01112,Group040.side01112_sound⟩
def t01113 : Card gx false := ⟨Group040.side01113,Group040.side01113_sound⟩
def t01114 : Card gx false := ⟨Group040.side01114,Group040.side01114_sound⟩
def t01115 : Card gx false := ⟨Group040.side01115,Group040.side01115_sound⟩
def t01116 : Card gx false := ⟨Group040.side01116,Group040.side01116_sound⟩
def t01117 : Card gx false := ⟨Group040.side01117,Group040.side01117_sound⟩
def t01118 : Card gx false := ⟨Group040.side01118,Group040.side01118_sound⟩
def t01119 : Card gx false := ⟨Group040.side01119,Group040.side01119_sound⟩
def t01120 : Card gx false := ⟨Group040.side01120,Group040.side01120_sound⟩
def t01121 : Card gx false := ⟨Group040.side01121,Group040.side01121_sound⟩
def t01122 : Card gx false := ⟨Group040.side01122,Group040.side01122_sound⟩
def t01123 : Card gx false := ⟨Group040.side01123,Group040.side01123_sound⟩
def t01124 : Card gx false := ⟨Group040.side01124,Group040.side01124_sound⟩
def t01125 : Card gx false := ⟨Group040.side01125,Group040.side01125_sound⟩
def t01126 : Card gx false := ⟨Group040.side01126,Group040.side01126_sound⟩
def t01127 : Card gx false := ⟨Group040.side01127,Group040.side01127_sound⟩
def t01128 : Card gx false := ⟨Group040.side01128,Group040.side01128_sound⟩
def t01129 : Card gx false := ⟨Group040.side01129,Group040.side01129_sound⟩
def t01130 : Card gx false := ⟨Group040.side01130,Group040.side01130_sound⟩
def t01131 : Card gx false := ⟨Group040.side01131,Group040.side01131_sound⟩
def t01132 : Card gx false := ⟨Group040.side01132,Group040.side01132_sound⟩
def t01133 : Card gx false := ⟨Group040.side01133,Group040.side01133_sound⟩
def t01134 : Card gx false := ⟨Group040.side01134,Group040.side01134_sound⟩
def t01135 : Card gx false := ⟨Group040.side01135,Group040.side01135_sound⟩
def t01136 : Card gx false := ⟨Group041.side01136,Group041.side01136_sound⟩
def t01137 : Card gx false := ⟨Group041.side01137,Group041.side01137_sound⟩
def t01138 : Card gx false := ⟨Group041.side01138,Group041.side01138_sound⟩
def t01139 : Card gx false := ⟨Group041.side01139,Group041.side01139_sound⟩
def t01140 : Card gx false := ⟨Group041.side01140,Group041.side01140_sound⟩
def t01141 : Card gx false := ⟨Group041.side01141,Group041.side01141_sound⟩
def t01142 : Card gx false := ⟨Group041.side01142,Group041.side01142_sound⟩
def t01143 : Card gx false := ⟨Group041.side01143,Group041.side01143_sound⟩
def t01144 : Card gx false := ⟨Group041.side01144,Group041.side01144_sound⟩
def t01145 : Card gx false := ⟨Group041.side01145,Group041.side01145_sound⟩
def t01146 : Card gx false := ⟨Group041.side01146,Group041.side01146_sound⟩
def t01147 : Card gx false := ⟨Group041.side01147,Group041.side01147_sound⟩
def t01148 : Card gx false := ⟨Group041.side01148,Group041.side01148_sound⟩
def t01149 : Card gx false := ⟨Group041.side01149,Group041.side01149_sound⟩
def t01150 : Card gx false := ⟨Group041.side01150,Group041.side01150_sound⟩
def t01151 : Card gx false := ⟨Group041.side01151,Group041.side01151_sound⟩
def t01152 : Card gx false := ⟨Group041.side01152,Group041.side01152_sound⟩
def t01153 : Card gx false := ⟨Group041.side01153,Group041.side01153_sound⟩
def t01154 : Card gx false := ⟨Group041.side01154,Group041.side01154_sound⟩
def t01155 : Card gx false := ⟨Group041.side01155,Group041.side01155_sound⟩
def t01156 : Card gx false := ⟨Group041.side01156,Group041.side01156_sound⟩
def t01157 : Card gx false := ⟨Group041.side01157,Group041.side01157_sound⟩
def t01158 : Card gx false := ⟨Group041.side01158,Group041.side01158_sound⟩
def t01159 : Card gx false := ⟨Group041.side01159,Group041.side01159_sound⟩
def t01160 : Card gx false := ⟨Group041.side01160,Group041.side01160_sound⟩
def t01161 : Card gx false := ⟨Group041.side01161,Group041.side01161_sound⟩
def t01162 : Card gx false := ⟨Group041.side01162,Group041.side01162_sound⟩
def t01163 : Card gx false := ⟨Group041.side01163,Group041.side01163_sound⟩
def t01164 : Card gx false := ⟨Group042.side01164,Group042.side01164_sound⟩
def t01165 : Card gx false := ⟨Group042.side01165,Group042.side01165_sound⟩
def t01166 : Card gx false := ⟨Group042.side01166,Group042.side01166_sound⟩
def t01167 : Card gx false := ⟨Group042.side01167,Group042.side01167_sound⟩
def t01168 : Card gx false := ⟨Group042.side01168,Group042.side01168_sound⟩
def t01169 : Card gx false := ⟨Group042.side01169,Group042.side01169_sound⟩
def t01170 : Card gx false := ⟨Group042.side01170,Group042.side01170_sound⟩
def t01171 : Card gx false := ⟨Group042.side01171,Group042.side01171_sound⟩
def t01172 : Card gx false := ⟨Group042.side01172,Group042.side01172_sound⟩
def t01173 : Card gx false := ⟨Group042.side01173,Group042.side01173_sound⟩
def t01174 : Card gx false := ⟨Group042.side01174,Group042.side01174_sound⟩
def t01175 : Card gx false := ⟨Group042.side01175,Group042.side01175_sound⟩
def t01176 : Card gx false := ⟨Group042.side01176,Group042.side01176_sound⟩
def t01177 : Card gx false := ⟨Group042.side01177,Group042.side01177_sound⟩
def t01178 : Card gx false := ⟨Group042.side01178,Group042.side01178_sound⟩
def t01179 : Card gx false := ⟨Group042.side01179,Group042.side01179_sound⟩

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left false 250000000000000000000000000
(.left true 125000000000000000000000000
(.left false 125000000000000000000000000
(.left true 15625000000000000000000000
(.left false 62500000000000000000000000
(.left false 31250000000000000000000000
(.left true 1953125000000000000000000
(.stop 255 t01014 t00197)
(.left true 6591796875000000000000000
(.stop 255 t01015 t00197)
(.stop 191 t01016 t00197)))
(.left true 1953125000000000000000000
(.stop 319 t01017 t00197)
(.left true 6591796875000000000000000
(.stop 255 t01018 t00197)
(.stop 255 t01019 t00197))))
(.left false 93750000000000000000000000
(.left true 1953125000000000000000000
(.stop 319 t01020 t00197)
(.left true 6591796875000000000000000
(.stop 319 t01021 t00197)
(.stop 319 t01022 t00197)))
(.left true 1953125000000000000000000
(.stop 319 t01023 t00197)
(.left true 6591796875000000000000000
(.stop 479 t01024 t00197)
(.stop 479 t01025 t00197)))))
(.left true 52734375000000000000000000
(.left false 62500000000000000000000000
(.left true 30517578125000000000000000
(.stop 191 t01026 t00197)
(.stop 159 t01027 t00197))
(.left true 30517578125000000000000000
(.left false 93750000000000000000000000
(.stop 255 t01028 t00197)
(.stop 319 t01029 t00197))
(.left false 93750000000000000000000000
(.stop 159 t01030 t00197)
(.stop 191 t01031 t00197))))
(.left false 62500000000000000000000000
(.stop 159 t01032 t00197)
(.left true 83740234375000000000000000
(.stop 159 t01033 t00197)
(.stop 127 t01034 t00197)))))
(.left true 15625000000000000000000000
(.left false 187500000000000000000000000
(.left true 1953125000000000000000000
(.stop 319 t01035 t00197)
(.left true 6591796875000000000000000
(.stop 639 t01036 t00197)
(.left false 156250000000000000000000000
(.stop 479 t01037 t00197)
(.stop 639 t01038 t00197))))
(.left true 1953125000000000000000000
(.stop 319 t01039 t00197)
(.left true 6591796875000000000000000
(.stop 639 t01040 t00197)
(.left true 10467529296875000000000000
(.stop 639 t01041 t00197)
(.stop 639 t01042 t00197)))))
(.left true 52734375000000000000000000
(.left false 187500000000000000000000000
(.left true 30517578125000000000000000
(.left false 156250000000000000000000000
(.left true 22247314453125000000000000
(.stop 319 t01043 t00197)
(.stop 319 t01044 t00197))
(.left true 22247314453125000000000000
(.stop 479 t01045 t00197)
(.stop 359 t01046 t00197)))
(.left false 156250000000000000000000000
(.stop 319 t01047 t00197)
(.stop 479 t01048 t00197)))
(.left true 30517578125000000000000000
(.left true 22247314453125000000000000
(.left false 218750000000000000000000000
(.stop 479 t01049 t00197)
(.stop 639 t01050 t00197))
(.left false 218750000000000000000000000
(.stop 479 t01051 t00197)
(.stop 639 t01052 t00197)))
(.left true 40618896484375000000000000
(.left false 218750000000000000000000000
(.stop 479 t01053 t00197)
(.stop 479 t01054 t00197))
(.left false 218750000000000000000000000
(.stop 359 t01055 t00197)
(.stop 479 t01056 t00197)))))
(.left false 187500000000000000000000000
(.left true 83740234375000000000000000
(.left false 156250000000000000000000000
(.stop 159 t01057 t00197)
(.stop 255 t01058 t00197))
(.stop 159 t01059 t00197))
(.left true 83740234375000000000000000
(.left false 218750000000000000000000000
(.stop 359 t01060 t00197)
(.left true 67047119140625000000000000
(.stop 359 t01061 t00197)
(.stop 255 t01062 t00197)))
(.left false 218750000000000000000000000
(.stop 159 t01063 t00197)
(.stop 191 t01064 t00197)))))))
(.left true 421875000000000000000000000
(.left false 125000000000000000000000000
(.left true 244140625000000000000000000
(.stop 95 t01065 t00197)
(.stop 63 t01066 t00197))
(.left true 244140625000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t01067 t00197)
(.stop 127 t01068 t00197))
(.stop 63 t01069 t00197)))
(.stop 47 t01070 t00197)))
(.left true 125000000000000000000000000
(.left false 375000000000000000000000000
(.left true 15625000000000000000000000
(.left true 1953125000000000000000000
(.stop 319 t01071 t00197)
(.left true 6591796875000000000000000
(.stop 639 t01072 t00197)
(.left false 312500000000000000000000000
(.stop 799 t01073 t00197)
(.stop 639 t01074 t00197))))
(.left true 52734375000000000000000000
(.left false 312500000000000000000000000
(.left true 30517578125000000000000000
(.left true 22247314453125000000000000
(.stop 639 t01075 t00197)
(.left false 281250000000000000000000000
(.stop 639 t01076 t00197)
(.stop 639 t01077 t00197)))
(.left true 40618896484375000000000000
(.left false 281250000000000000000000000
(.stop 639 t01078 t00197)
(.stop 799 t01079 t00197))
(.left false 281250000000000000000000000
(.stop 479 t01080 t00197)
(.stop 639 t01081 t00197))))
(.left true 30517578125000000000000000
(.left true 22247314453125000000000000
(.stop 639 t01082 t00197)
(.stop 999 t01083 t00197))
(.left true 40618896484375000000000000
(.left true 35327911376953125000000000
(.stop 799 t01084 t00197)
(.stop 999 t01085 t00197))
(.left false 343750000000000000000000000
(.stop 799 t01086 t00197)
(.stop 799 t01087 t00197)))))
(.left false 312500000000000000000000000
(.left true 83740234375000000000000000
(.left true 67047119140625000000000000
(.left false 281250000000000000000000000
(.stop 479 t01088 t00197)
(.stop 479 t01089 t00197))
(.left false 281250000000000000000000000
(.stop 319 t01090 t00197)
(.stop 359 t01091 t00197)))
(.left true 102996826171875000000000000
(.stop 319 t01092 t00197)
(.stop 159 t01093 t00197)))
(.left true 83740234375000000000000000
(.left true 67047119140625000000000000
(.left false 343750000000000000000000000
(.stop 639 t01094 t00197)
(.stop 639 t01095 t00197))
(.left false 343750000000000000000000000
(.stop 479 t01096 t00197)
(.stop 479 t01097 t00197)))
(.left true 102996826171875000000000000
(.stop 359 t01098 t00197)
(.stop 191 t01099 t00197))))))
(.left true 15625000000000000000000000
(.left true 1953125000000000000000000
(.stop 319 t01100 t00197)
(.left true 6591796875000000000000000
(.stop 639 t01101 t00197)
(.stop 799 t01102 t00197)))
(.left true 52734375000000000000000000
(.left true 30517578125000000000000000
(.left true 22247314453125000000000000
(.stop 1199 t01103 t00197)
(.left false 437500000000000000000000000
(.stop 999 t01104 t00197)
(.stop 799 t01105 t00197)))
(.left false 437500000000000000000000000
(.left true 40618896484375000000000000
(.stop 1399 t01106 t00197)
(.left true 46413421630859375000000000
(.stop 999 t01107 t00197)
(.stop 799 t01108 t00197)))
(.left true 40618896484375000000000000
(.stop 999 t01109 t00197)
(.stop 999 t01110 t00197))))
(.left true 83740234375000000000000000
(.left false 437500000000000000000000000
(.left true 67047119140625000000000000
(.left true 59604644775390625000000000
(.stop 799 t01111 t00197)
(.stop 799 t01112 t00197))
(.left true 75084686279296875000000000
(.stop 639 t01113 t00197)
(.stop 479 t01114 t00197)))
(.left true 67047119140625000000000000
(.stop 999 t01115 t00197)
(.stop 799 t01116 t00197)))
(.left false 437500000000000000000000000
(.left true 102996826171875000000000000
(.stop 359 t01117 t00197)
(.stop 255 t01118 t00197))
(.left true 102996826171875000000000000
(.stop 479 t01119 t00197)
(.stop 255 t01120 t00197)))))))
(.left true 421875000000000000000000000
(.left false 375000000000000000000000000
(.left true 244140625000000000000000000
(.left false 312500000000000000000000000
(.left true 177978515625000000000000000
(.stop 127 t01121 t00197)
(.stop 95 t01122 t00197))
(.left true 177978515625000000000000000
(.stop 127 t01123 t00197)
(.stop 95 t01124 t00197)))
(.stop 63 t01125 t00197))
(.left true 244140625000000000000000000
(.left true 177978515625000000000000000
(.left false 437500000000000000000000000
(.stop 159 t01126 t00197)
(.stop 159 t01127 t00197))
(.stop 95 t01128 t00197))
(.stop 63 t01129 t00197)))
(.left false 375000000000000000000000000
(.stop 47 t01130 t00197)
(.stop 47 t01131 t00197)))))
(.left false 750000000000000000000000000
(.left true 125000000000000000000000000
(.left true 15625000000000000000000000
(.left false 625000000000000000000000000
(.stop 799 t01132 t00197)
(.stop 639 t01133 t00197))
(.left false 625000000000000000000000000
(.left true 52734375000000000000000000
(.left true 30517578125000000000000000
(.left true 22247314453125000000000000
(.stop 639 t01134 t00197)
(.stop 799 t01135 t00197))
(.left true 40618896484375000000000000
(.stop 1199 t01136 t00197)
(.left false 562500000000000000000000000
(.stop 799 t01137 t00197)
(.stop 639 t01138 t00197))))
(.left true 83740234375000000000000000
(.left true 67047119140625000000000000
(.left false 562500000000000000000000000
(.stop 639 t01139 t00197)
(.stop 639 t01140 t00197))
(.left false 562500000000000000000000000
(.stop 479 t01141 t00197)
(.stop 479 t01142 t00197)))
(.left false 562500000000000000000000000
(.left true 102996826171875000000000000
(.stop 479 t01143 t00197)
(.stop 319 t01144 t00197))
(.stop 479 t01145 t00197))))
(.left true 52734375000000000000000000
(.left true 30517578125000000000000000
(.stop 639 t01146 t00197)
(.stop 999 t01147 t00197))
(.left true 83740234375000000000000000
(.left true 67047119140625000000000000
(.stop 639 t01148 t00197)
(.stop 479 t01149 t00197))
(.left true 102996826171875000000000000
(.stop 479 t01150 t00197)
(.stop 319 t01151 t00197))))))
(.left true 421875000000000000000000000
(.left false 625000000000000000000000000
(.left true 244140625000000000000000000
(.left true 177978515625000000000000000
(.left false 562500000000000000000000000
(.stop 159 t01152 t00197)
(.stop 159 t01153 t00197))
(.stop 95 t01154 t00197))
(.stop 63 t01155 t00197))
(.left true 244140625000000000000000000
(.left true 177978515625000000000000000
(.stop 255 t01156 t00197)
(.stop 95 t01157 t00197))
(.stop 63 t01158 t00197)))
(.left false 625000000000000000000000000
(.stop 47 t01159 t00197)
(.stop 47 t01160 t00197))))
(.left false 875000000000000000000000000
(.left true 125000000000000000000000000
(.left true 15625000000000000000000000
(.stop 639 t01161 t00197)
(.left true 52734375000000000000000000
(.left true 30517578125000000000000000
(.stop 639 t01162 t00197)
(.stop 639 t01163 t00197))
(.left true 83740234375000000000000000
(.stop 639 t01164 t00197)
(.stop 479 t01165 t00197))))
(.left true 421875000000000000000000000
(.left true 244140625000000000000000000
(.left true 177978515625000000000000000
(.stop 159 t01166 t00197)
(.stop 95 t01167 t00197))
(.stop 63 t01168 t00197))
(.left true 669921875000000000000000000
(.stop 31 t01169 t00197)
(.stop 23 t01170 t00197))))
(.left true 125000000000000000000000000
(.left true 15625000000000000000000000
(.stop 479 t01171 t00197)
(.left true 52734375000000000000000000
(.stop 639 t01172 t00197)
(.left true 83740234375000000000000000
(.stop 479 t01173 t00197)
(.stop 359 t01174 t00197))))
(.left true 421875000000000000000000000
(.left true 244140625000000000000000000
(.left true 177978515625000000000000000
(.stop 127 t01175 t00197)
(.stop 95 t01176 t00197))
(.stop 95 t01177 t00197))
(.left true 669921875000000000000000000
(.stop 47 t01178 t00197)
(.stop 23 t01179 t00197)))))))

theorem tree00_ok : Route.test 145 1599 68029598374747 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ solo) : Packed.Proved valid_unit valid_null
    (soloForm row h) 145 1599 row.intermediate := by
  intro i j hi hj
  have ha : i = false := hi.resolve_right (by norm_num [unitRange])
  have hb : j = false := hj.resolve_right (by norm_num [nullRange])
  subst i j
  exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R004
