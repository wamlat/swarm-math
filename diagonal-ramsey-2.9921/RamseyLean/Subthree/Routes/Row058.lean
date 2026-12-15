import Subthree.CheckedTree
import Subthree.Sides.Part366
import Subthree.Sides.Part367
import Subthree.Sides.Part368
import Subthree.Sides.Part369
import Subthree.Sides.Part370
import Subthree.Sides.Part371
import Subthree.Sides.Part372

/-! All 2584 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R058
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b4,13,12,0,88610088,62353813137495⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨260,92,0,0⟩
def gy : Grid := ⟨240,92,0,0⟩

lemma gx_ok (h : row ∈ pairs) : gx.Matches (pairForm row h) 92 false := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gx,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def x0 : Box := ⟨0,285000000000000000000000000,0,5000000000000000000000000000,0,1000000000000000000000000000,false⟩
lemma x0_ok : x0.Matches ((valid_wide row.band).initial false) := by
  constructor <;> norm_num [x0,Cells.Valid.initial,wide,row,Band.L,val,D]

def x1 : Box := ⟨285000000000000000000000000,0,0,285000000000000000000000000,0,1000000000000000000000000000,true⟩
lemma x1_ok : x1.Matches ((valid_wide row.band).initial true) := by
  constructor <;> norm_num [x1,Cells.Valid.initial,wide,row,Band.L,val,D]

lemma gy_ok (h : row ∈ pairs) : gy.Matches (pairForm row h) 92 true := by
  norm_num [Grid.Matches,Grid.param,Grid.offset,gy,pairForm,row,PairRow.s,PairRow.t,PairRow.z]

def y0 : Box := ⟨0,285000000000000000000000000,0,340000000000000000000000000,0,825000000000000000000000000,false⟩
lemma y0_ok : y0.Matches ((valid_narrow row.band).initial false) := by
  constructor <;> norm_num [y0,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def y1 : Box := ⟨285000000000000000000000000,0,0,285000000000000000000000000,0,825000000000000000000000000,true⟩
lemma y1_ok : y1.Matches ((valid_narrow row.band).initial true) := by
  constructor <;> norm_num [y1,Cells.Valid.initial,narrow,row,Band.L,Band.U,Band.cap,val,D]

def t30134 : Card gx false := ⟨Group366.side30134,Group366.side30134_sound⟩
def t30135 : Card gy true := ⟨Group366.side30135,Group366.side30135_sound⟩
def t30136 : Card gx false := ⟨Group366.side30136,Group366.side30136_sound⟩
def t30137 : Card gy true := ⟨Group366.side30137,Group366.side30137_sound⟩
def t30138 : Card gy true := ⟨Group366.side30138,Group366.side30138_sound⟩
def t30139 : Card gy true := ⟨Group366.side30139,Group366.side30139_sound⟩
def t30140 : Card gy true := ⟨Group366.side30140,Group366.side30140_sound⟩
def t30141 : Card gx false := ⟨Group366.side30141,Group366.side30141_sound⟩
def t30142 : Card gy true := ⟨Group366.side30142,Group366.side30142_sound⟩
def t30143 : Card gy true := ⟨Group366.side30143,Group366.side30143_sound⟩
def t30144 : Card gx false := ⟨Group366.side30144,Group366.side30144_sound⟩
def t30145 : Card gx false := ⟨Group366.side30145,Group366.side30145_sound⟩
def t30146 : Card gx false := ⟨Group366.side30146,Group366.side30146_sound⟩
def t30147 : Card gx false := ⟨Group366.side30147,Group366.side30147_sound⟩
def t30148 : Card gy true := ⟨Group366.side30148,Group366.side30148_sound⟩
def t30149 : Card gy true := ⟨Group366.side30149,Group366.side30149_sound⟩
def t30150 : Card gx false := ⟨Group366.side30150,Group366.side30150_sound⟩
def t30151 : Card gx false := ⟨Group366.side30151,Group366.side30151_sound⟩
def t30152 : Card gx false := ⟨Group366.side30152,Group366.side30152_sound⟩
def t30153 : Card gy true := ⟨Group366.side30153,Group366.side30153_sound⟩
def t30154 : Card gy true := ⟨Group366.side30154,Group366.side30154_sound⟩
def t30155 : Card gx false := ⟨Group366.side30155,Group366.side30155_sound⟩
def t30156 : Card gx false := ⟨Group366.side30156,Group366.side30156_sound⟩
def t30157 : Card gy true := ⟨Group366.side30157,Group366.side30157_sound⟩
def t30158 : Card gy true := ⟨Group366.side30158,Group366.side30158_sound⟩
def t30159 : Card gy true := ⟨Group366.side30159,Group366.side30159_sound⟩
def t30160 : Card gy true := ⟨Group366.side30160,Group366.side30160_sound⟩
def t30161 : Card gx false := ⟨Group366.side30161,Group366.side30161_sound⟩
def t30162 : Card gx false := ⟨Group366.side30162,Group366.side30162_sound⟩
def t30163 : Card gx false := ⟨Group366.side30163,Group366.side30163_sound⟩
def t30164 : Card gx false := ⟨Group366.side30164,Group366.side30164_sound⟩
def t30165 : Card gx false := ⟨Group366.side30165,Group366.side30165_sound⟩
def t30166 : Card gx false := ⟨Group366.side30166,Group366.side30166_sound⟩
def t30167 : Card gy true := ⟨Group366.side30167,Group366.side30167_sound⟩
def t30168 : Card gy true := ⟨Group366.side30168,Group366.side30168_sound⟩
def t30169 : Card gy true := ⟨Group366.side30169,Group366.side30169_sound⟩
def t30170 : Card gy true := ⟨Group366.side30170,Group366.side30170_sound⟩
def t30171 : Card gx false := ⟨Group366.side30171,Group366.side30171_sound⟩
def t30172 : Card gx false := ⟨Group366.side30172,Group366.side30172_sound⟩
def t30173 : Card gy true := ⟨Group366.side30173,Group366.side30173_sound⟩
def t30174 : Card gy true := ⟨Group366.side30174,Group366.side30174_sound⟩
def t30175 : Card gy true := ⟨Group366.side30175,Group366.side30175_sound⟩
def t30176 : Card gy true := ⟨Group366.side30176,Group366.side30176_sound⟩
def t30177 : Card gy true := ⟨Group366.side30177,Group366.side30177_sound⟩
def t30178 : Card gy true := ⟨Group366.side30178,Group366.side30178_sound⟩
def t30179 : Card gx false := ⟨Group366.side30179,Group366.side30179_sound⟩
def t30180 : Card gy true := ⟨Group366.side30180,Group366.side30180_sound⟩
def t30181 : Card gx false := ⟨Group366.side30181,Group366.side30181_sound⟩
def t30182 : Card gy true := ⟨Group366.side30182,Group366.side30182_sound⟩
def t30183 : Card gy true := ⟨Group366.side30183,Group366.side30183_sound⟩
def t30184 : Card gx false := ⟨Group366.side30184,Group366.side30184_sound⟩
def t30185 : Card gx false := ⟨Group366.side30185,Group366.side30185_sound⟩
def t30186 : Card gy true := ⟨Group366.side30186,Group366.side30186_sound⟩
def t30187 : Card gy true := ⟨Group366.side30187,Group366.side30187_sound⟩
def t30188 : Card gy true := ⟨Group366.side30188,Group366.side30188_sound⟩
def t30189 : Card gy true := ⟨Group366.side30189,Group366.side30189_sound⟩
def t30190 : Card gy true := ⟨Group366.side30190,Group366.side30190_sound⟩
def t30191 : Card gy true := ⟨Group366.side30191,Group366.side30191_sound⟩
def t30192 : Card gy true := ⟨Group367.side30192,Group367.side30192_sound⟩
def t30193 : Card gy true := ⟨Group367.side30193,Group367.side30193_sound⟩
def t30194 : Card gy true := ⟨Group367.side30194,Group367.side30194_sound⟩
def t30195 : Card gx false := ⟨Group367.side30195,Group367.side30195_sound⟩
def t30196 : Card gx false := ⟨Group367.side30196,Group367.side30196_sound⟩
def t30197 : Card gy true := ⟨Group367.side30197,Group367.side30197_sound⟩
def t30198 : Card gy true := ⟨Group367.side30198,Group367.side30198_sound⟩
def t30199 : Card gy true := ⟨Group367.side30199,Group367.side30199_sound⟩
def t30200 : Card gx false := ⟨Group367.side30200,Group367.side30200_sound⟩
def t30201 : Card gx false := ⟨Group367.side30201,Group367.side30201_sound⟩
def t30202 : Card gy true := ⟨Group367.side30202,Group367.side30202_sound⟩
def t30203 : Card gy true := ⟨Group367.side30203,Group367.side30203_sound⟩
def t30204 : Card gx false := ⟨Group367.side30204,Group367.side30204_sound⟩
def t30205 : Card gx false := ⟨Group367.side30205,Group367.side30205_sound⟩
def t30206 : Card gy true := ⟨Group367.side30206,Group367.side30206_sound⟩
def t30207 : Card gy true := ⟨Group367.side30207,Group367.side30207_sound⟩
def t30208 : Card gy true := ⟨Group367.side30208,Group367.side30208_sound⟩
def t30209 : Card gx false := ⟨Group367.side30209,Group367.side30209_sound⟩
def t30210 : Card gx false := ⟨Group367.side30210,Group367.side30210_sound⟩
def t30211 : Card gy true := ⟨Group367.side30211,Group367.side30211_sound⟩
def t30212 : Card gy true := ⟨Group367.side30212,Group367.side30212_sound⟩
def t30213 : Card gx false := ⟨Group367.side30213,Group367.side30213_sound⟩
def t30214 : Card gx false := ⟨Group367.side30214,Group367.side30214_sound⟩
def t30215 : Card gx false := ⟨Group367.side30215,Group367.side30215_sound⟩
def t30216 : Card gy true := ⟨Group367.side30216,Group367.side30216_sound⟩
def t30217 : Card gx false := ⟨Group367.side30217,Group367.side30217_sound⟩
def t30218 : Card gy true := ⟨Group367.side30218,Group367.side30218_sound⟩
def t30219 : Card gy true := ⟨Group367.side30219,Group367.side30219_sound⟩
def t30220 : Card gy true := ⟨Group367.side30220,Group367.side30220_sound⟩
def t30221 : Card gx false := ⟨Group367.side30221,Group367.side30221_sound⟩
def t30222 : Card gx false := ⟨Group367.side30222,Group367.side30222_sound⟩
def t30223 : Card gx false := ⟨Group367.side30223,Group367.side30223_sound⟩
def t30224 : Card gx false := ⟨Group367.side30224,Group367.side30224_sound⟩
def t30225 : Card gx false := ⟨Group367.side30225,Group367.side30225_sound⟩
def t30226 : Card gx false := ⟨Group367.side30226,Group367.side30226_sound⟩
def t30227 : Card gx false := ⟨Group367.side30227,Group367.side30227_sound⟩
def t30228 : Card gx false := ⟨Group367.side30228,Group367.side30228_sound⟩
def t30229 : Card gx false := ⟨Group367.side30229,Group367.side30229_sound⟩
def t30230 : Card gx false := ⟨Group367.side30230,Group367.side30230_sound⟩
def t30231 : Card gx false := ⟨Group367.side30231,Group367.side30231_sound⟩
def t30232 : Card gx false := ⟨Group367.side30232,Group367.side30232_sound⟩
def t30233 : Card gx false := ⟨Group367.side30233,Group367.side30233_sound⟩
def t30234 : Card gx false := ⟨Group367.side30234,Group367.side30234_sound⟩
def t30235 : Card gx false := ⟨Group367.side30235,Group367.side30235_sound⟩
def t30236 : Card gy true := ⟨Group367.side30236,Group367.side30236_sound⟩
def t30237 : Card gy true := ⟨Group367.side30237,Group367.side30237_sound⟩
def t30238 : Card gx false := ⟨Group367.side30238,Group367.side30238_sound⟩
def t30239 : Card gx false := ⟨Group367.side30239,Group367.side30239_sound⟩
def t30240 : Card gx false := ⟨Group367.side30240,Group367.side30240_sound⟩
def t30241 : Card gy true := ⟨Group367.side30241,Group367.side30241_sound⟩
def t30242 : Card gy true := ⟨Group367.side30242,Group367.side30242_sound⟩
def t30243 : Card gx false := ⟨Group367.side30243,Group367.side30243_sound⟩
def t30244 : Card gx false := ⟨Group367.side30244,Group367.side30244_sound⟩
def t30245 : Card gx false := ⟨Group367.side30245,Group367.side30245_sound⟩
def t30246 : Card gx false := ⟨Group367.side30246,Group367.side30246_sound⟩
def t30247 : Card gx false := ⟨Group367.side30247,Group367.side30247_sound⟩
def t30248 : Card gy true := ⟨Group367.side30248,Group367.side30248_sound⟩
def t30249 : Card gy true := ⟨Group367.side30249,Group367.side30249_sound⟩
def t30250 : Card gx false := ⟨Group367.side30250,Group367.side30250_sound⟩
def t30251 : Card gy true := ⟨Group367.side30251,Group367.side30251_sound⟩
def t30252 : Card gx false := ⟨Group367.side30252,Group367.side30252_sound⟩
def t30253 : Card gy true := ⟨Group367.side30253,Group367.side30253_sound⟩
def t30254 : Card gy true := ⟨Group367.side30254,Group367.side30254_sound⟩
def t30255 : Card gy true := ⟨Group367.side30255,Group367.side30255_sound⟩
def t30256 : Card gy true := ⟨Group367.side30256,Group367.side30256_sound⟩
def t30257 : Card gy true := ⟨Group367.side30257,Group367.side30257_sound⟩
def t30258 : Card gy true := ⟨Group367.side30258,Group367.side30258_sound⟩
def t30259 : Card gy true := ⟨Group367.side30259,Group367.side30259_sound⟩
def t30260 : Card gy true := ⟨Group367.side30260,Group367.side30260_sound⟩
def t30261 : Card gy true := ⟨Group367.side30261,Group367.side30261_sound⟩
def t30262 : Card gy true := ⟨Group367.side30262,Group367.side30262_sound⟩
def t30263 : Card gy true := ⟨Group367.side30263,Group367.side30263_sound⟩
def t30264 : Card gy true := ⟨Group367.side30264,Group367.side30264_sound⟩
def t30265 : Card gy true := ⟨Group367.side30265,Group367.side30265_sound⟩
def t30266 : Card gy true := ⟨Group367.side30266,Group367.side30266_sound⟩
def t30267 : Card gy true := ⟨Group367.side30267,Group367.side30267_sound⟩
def t30268 : Card gy true := ⟨Group368.side30268,Group368.side30268_sound⟩
def t30269 : Card gx false := ⟨Group368.side30269,Group368.side30269_sound⟩
def t30270 : Card gx false := ⟨Group368.side30270,Group368.side30270_sound⟩
def t30271 : Card gx false := ⟨Group368.side30271,Group368.side30271_sound⟩
def t30272 : Card gx false := ⟨Group368.side30272,Group368.side30272_sound⟩
def t30273 : Card gx false := ⟨Group368.side30273,Group368.side30273_sound⟩
def t30274 : Card gx false := ⟨Group368.side30274,Group368.side30274_sound⟩
def t30275 : Card gx false := ⟨Group368.side30275,Group368.side30275_sound⟩
def t30276 : Card gx false := ⟨Group368.side30276,Group368.side30276_sound⟩
def t30277 : Card gx false := ⟨Group368.side30277,Group368.side30277_sound⟩
def t30278 : Card gx false := ⟨Group368.side30278,Group368.side30278_sound⟩
def t30279 : Card gy true := ⟨Group368.side30279,Group368.side30279_sound⟩
def t30280 : Card gy true := ⟨Group368.side30280,Group368.side30280_sound⟩
def t30281 : Card gx false := ⟨Group368.side30281,Group368.side30281_sound⟩
def t30282 : Card gx false := ⟨Group368.side30282,Group368.side30282_sound⟩
def t30283 : Card gy true := ⟨Group368.side30283,Group368.side30283_sound⟩
def t30284 : Card gx false := ⟨Group368.side30284,Group368.side30284_sound⟩
def t30285 : Card gy true := ⟨Group368.side30285,Group368.side30285_sound⟩
def t30286 : Card gx false := ⟨Group368.side30286,Group368.side30286_sound⟩
def t30287 : Card gx false := ⟨Group368.side30287,Group368.side30287_sound⟩
def t30288 : Card gx false := ⟨Group368.side30288,Group368.side30288_sound⟩
def t30289 : Card gy true := ⟨Group368.side30289,Group368.side30289_sound⟩
def t30290 : Card gy true := ⟨Group368.side30290,Group368.side30290_sound⟩
def t30291 : Card gy true := ⟨Group368.side30291,Group368.side30291_sound⟩
def t30292 : Card gy true := ⟨Group368.side30292,Group368.side30292_sound⟩
def t30293 : Card gy true := ⟨Group368.side30293,Group368.side30293_sound⟩
def t30294 : Card gy true := ⟨Group368.side30294,Group368.side30294_sound⟩
def t30295 : Card gy true := ⟨Group368.side30295,Group368.side30295_sound⟩
def t30296 : Card gx false := ⟨Group368.side30296,Group368.side30296_sound⟩
def t30297 : Card gx false := ⟨Group368.side30297,Group368.side30297_sound⟩
def t30298 : Card gx false := ⟨Group368.side30298,Group368.side30298_sound⟩
def t30299 : Card gx false := ⟨Group368.side30299,Group368.side30299_sound⟩
def t30300 : Card gx false := ⟨Group368.side30300,Group368.side30300_sound⟩
def t30301 : Card gy true := ⟨Group368.side30301,Group368.side30301_sound⟩
def t30302 : Card gy true := ⟨Group368.side30302,Group368.side30302_sound⟩
def t30303 : Card gx false := ⟨Group368.side30303,Group368.side30303_sound⟩
def t30304 : Card gx false := ⟨Group368.side30304,Group368.side30304_sound⟩
def t30305 : Card gx false := ⟨Group368.side30305,Group368.side30305_sound⟩
def t30306 : Card gx false := ⟨Group368.side30306,Group368.side30306_sound⟩
def t30307 : Card gy true := ⟨Group368.side30307,Group368.side30307_sound⟩
def t30308 : Card gy true := ⟨Group368.side30308,Group368.side30308_sound⟩
def t30309 : Card gx false := ⟨Group368.side30309,Group368.side30309_sound⟩
def t30310 : Card gx false := ⟨Group368.side30310,Group368.side30310_sound⟩
def t30311 : Card gy true := ⟨Group368.side30311,Group368.side30311_sound⟩
def t30312 : Card gy true := ⟨Group368.side30312,Group368.side30312_sound⟩
def t30313 : Card gy true := ⟨Group368.side30313,Group368.side30313_sound⟩
def t30314 : Card gy true := ⟨Group368.side30314,Group368.side30314_sound⟩
def t30315 : Card gx false := ⟨Group368.side30315,Group368.side30315_sound⟩
def t30316 : Card gy true := ⟨Group368.side30316,Group368.side30316_sound⟩
def t30317 : Card gx false := ⟨Group368.side30317,Group368.side30317_sound⟩
def t30318 : Card gy true := ⟨Group368.side30318,Group368.side30318_sound⟩
def t30319 : Card gx false := ⟨Group368.side30319,Group368.side30319_sound⟩
def t30320 : Card gy true := ⟨Group368.side30320,Group368.side30320_sound⟩
def t30321 : Card gx false := ⟨Group368.side30321,Group368.side30321_sound⟩
def t30322 : Card gx false := ⟨Group368.side30322,Group368.side30322_sound⟩
def t30323 : Card gx false := ⟨Group368.side30323,Group368.side30323_sound⟩
def t30324 : Card gx false := ⟨Group368.side30324,Group368.side30324_sound⟩
def t30325 : Card gx false := ⟨Group368.side30325,Group368.side30325_sound⟩
def t30326 : Card gx false := ⟨Group368.side30326,Group368.side30326_sound⟩
def t30327 : Card gx false := ⟨Group368.side30327,Group368.side30327_sound⟩
def t30328 : Card gx false := ⟨Group368.side30328,Group368.side30328_sound⟩
def t30329 : Card gx false := ⟨Group368.side30329,Group368.side30329_sound⟩
def t30330 : Card gy true := ⟨Group368.side30330,Group368.side30330_sound⟩
def t30331 : Card gy true := ⟨Group368.side30331,Group368.side30331_sound⟩
def t30332 : Card gx false := ⟨Group368.side30332,Group368.side30332_sound⟩
def t30333 : Card gx false := ⟨Group368.side30333,Group368.side30333_sound⟩
def t30334 : Card gx false := ⟨Group368.side30334,Group368.side30334_sound⟩
def t30335 : Card gx false := ⟨Group368.side30335,Group368.side30335_sound⟩
def t30336 : Card gx false := ⟨Group368.side30336,Group368.side30336_sound⟩
def t30337 : Card gx false := ⟨Group368.side30337,Group368.side30337_sound⟩
def t30338 : Card gy true := ⟨Group368.side30338,Group368.side30338_sound⟩
def t30339 : Card gx false := ⟨Group368.side30339,Group368.side30339_sound⟩
def t30340 : Card gx false := ⟨Group368.side30340,Group368.side30340_sound⟩
def t30341 : Card gy true := ⟨Group368.side30341,Group368.side30341_sound⟩
def t30342 : Card gy true := ⟨Group368.side30342,Group368.side30342_sound⟩
def t30343 : Card gx false := ⟨Group368.side30343,Group368.side30343_sound⟩
def t30344 : Card gx false := ⟨Group368.side30344,Group368.side30344_sound⟩
def t30345 : Card gx false := ⟨Group368.side30345,Group368.side30345_sound⟩
def t30346 : Card gx false := ⟨Group368.side30346,Group368.side30346_sound⟩
def t30347 : Card gx false := ⟨Group369.side30347,Group369.side30347_sound⟩
def t30348 : Card gx false := ⟨Group369.side30348,Group369.side30348_sound⟩
def t30349 : Card gx false := ⟨Group369.side30349,Group369.side30349_sound⟩
def t30350 : Card gx false := ⟨Group369.side30350,Group369.side30350_sound⟩
def t30351 : Card gx false := ⟨Group369.side30351,Group369.side30351_sound⟩
def t30352 : Card gx false := ⟨Group369.side30352,Group369.side30352_sound⟩
def t30353 : Card gx false := ⟨Group369.side30353,Group369.side30353_sound⟩
def t30354 : Card gx false := ⟨Group369.side30354,Group369.side30354_sound⟩
def t30355 : Card gy true := ⟨Group369.side30355,Group369.side30355_sound⟩
def t30356 : Card gx false := ⟨Group369.side30356,Group369.side30356_sound⟩
def t30357 : Card gx false := ⟨Group369.side30357,Group369.side30357_sound⟩
def t30358 : Card gy true := ⟨Group369.side30358,Group369.side30358_sound⟩
def t30359 : Card gy true := ⟨Group369.side30359,Group369.side30359_sound⟩
def t30360 : Card gx false := ⟨Group369.side30360,Group369.side30360_sound⟩
def t30361 : Card gx false := ⟨Group369.side30361,Group369.side30361_sound⟩
def t30362 : Card gx false := ⟨Group369.side30362,Group369.side30362_sound⟩
def t30363 : Card gx false := ⟨Group369.side30363,Group369.side30363_sound⟩
def t30364 : Card gx false := ⟨Group369.side30364,Group369.side30364_sound⟩
def t30365 : Card gy true := ⟨Group369.side30365,Group369.side30365_sound⟩
def t30366 : Card gy true := ⟨Group369.side30366,Group369.side30366_sound⟩
def t30367 : Card gy true := ⟨Group369.side30367,Group369.side30367_sound⟩
def t30368 : Card gy true := ⟨Group369.side30368,Group369.side30368_sound⟩
def t30369 : Card gy true := ⟨Group369.side30369,Group369.side30369_sound⟩
def t30370 : Card gy true := ⟨Group369.side30370,Group369.side30370_sound⟩
def t30371 : Card gx false := ⟨Group369.side30371,Group369.side30371_sound⟩
def t30372 : Card gx false := ⟨Group369.side30372,Group369.side30372_sound⟩
def t30373 : Card gx false := ⟨Group369.side30373,Group369.side30373_sound⟩
def t30374 : Card gx false := ⟨Group369.side30374,Group369.side30374_sound⟩
def t30375 : Card gy true := ⟨Group369.side30375,Group369.side30375_sound⟩
def t30376 : Card gy true := ⟨Group369.side30376,Group369.side30376_sound⟩
def t30377 : Card gx false := ⟨Group369.side30377,Group369.side30377_sound⟩
def t30378 : Card gx false := ⟨Group369.side30378,Group369.side30378_sound⟩
def t30379 : Card gx false := ⟨Group369.side30379,Group369.side30379_sound⟩
def t30380 : Card gy true := ⟨Group369.side30380,Group369.side30380_sound⟩
def t30381 : Card gy true := ⟨Group369.side30381,Group369.side30381_sound⟩
def t30382 : Card gx false := ⟨Group369.side30382,Group369.side30382_sound⟩
def t30383 : Card gy true := ⟨Group369.side30383,Group369.side30383_sound⟩
def t30384 : Card gy true := ⟨Group369.side30384,Group369.side30384_sound⟩
def t30385 : Card gx false := ⟨Group369.side30385,Group369.side30385_sound⟩
def t30386 : Card gx false := ⟨Group369.side30386,Group369.side30386_sound⟩
def t30387 : Card gx false := ⟨Group369.side30387,Group369.side30387_sound⟩
def t30388 : Card gx false := ⟨Group369.side30388,Group369.side30388_sound⟩
def t30389 : Card gx false := ⟨Group369.side30389,Group369.side30389_sound⟩
def t30390 : Card gx false := ⟨Group369.side30390,Group369.side30390_sound⟩
def t30391 : Card gx false := ⟨Group369.side30391,Group369.side30391_sound⟩
def t30392 : Card gx false := ⟨Group369.side30392,Group369.side30392_sound⟩
def t30393 : Card gx false := ⟨Group369.side30393,Group369.side30393_sound⟩
def t30394 : Card gx false := ⟨Group369.side30394,Group369.side30394_sound⟩
def t30395 : Card gx false := ⟨Group369.side30395,Group369.side30395_sound⟩
def t30396 : Card gx false := ⟨Group369.side30396,Group369.side30396_sound⟩
def t30397 : Card gx false := ⟨Group369.side30397,Group369.side30397_sound⟩
def t30398 : Card gx false := ⟨Group369.side30398,Group369.side30398_sound⟩
def t30399 : Card gx false := ⟨Group369.side30399,Group369.side30399_sound⟩
def t30400 : Card gx false := ⟨Group369.side30400,Group369.side30400_sound⟩
def t30401 : Card gx false := ⟨Group369.side30401,Group369.side30401_sound⟩
def t30402 : Card gx false := ⟨Group369.side30402,Group369.side30402_sound⟩
def t30403 : Card gx false := ⟨Group369.side30403,Group369.side30403_sound⟩
def t30404 : Card gx false := ⟨Group369.side30404,Group369.side30404_sound⟩
def t30405 : Card gx false := ⟨Group369.side30405,Group369.side30405_sound⟩
def t30406 : Card gx false := ⟨Group369.side30406,Group369.side30406_sound⟩
def t30407 : Card gx false := ⟨Group369.side30407,Group369.side30407_sound⟩
def t30408 : Card gx false := ⟨Group369.side30408,Group369.side30408_sound⟩
def t30409 : Card gx false := ⟨Group369.side30409,Group369.side30409_sound⟩
def t30410 : Card gx false := ⟨Group369.side30410,Group369.side30410_sound⟩
def t30411 : Card gx false := ⟨Group369.side30411,Group369.side30411_sound⟩
def t30412 : Card gx false := ⟨Group369.side30412,Group369.side30412_sound⟩
def t30413 : Card gx false := ⟨Group369.side30413,Group369.side30413_sound⟩
def t30414 : Card gx false := ⟨Group369.side30414,Group369.side30414_sound⟩
def t30415 : Card gx false := ⟨Group369.side30415,Group369.side30415_sound⟩
def t30416 : Card gx false := ⟨Group369.side30416,Group369.side30416_sound⟩
def t30417 : Card gy true := ⟨Group369.side30417,Group369.side30417_sound⟩
def t30418 : Card gx false := ⟨Group369.side30418,Group369.side30418_sound⟩
def t30419 : Card gx false := ⟨Group369.side30419,Group369.side30419_sound⟩
def t30420 : Card gy true := ⟨Group369.side30420,Group369.side30420_sound⟩
def t30421 : Card gx false := ⟨Group369.side30421,Group369.side30421_sound⟩
def t30422 : Card gx false := ⟨Group369.side30422,Group369.side30422_sound⟩
def t30423 : Card gx false := ⟨Group369.side30423,Group369.side30423_sound⟩
def t30424 : Card gx false := ⟨Group369.side30424,Group369.side30424_sound⟩
def t30425 : Card gx false := ⟨Group369.side30425,Group369.side30425_sound⟩
def t30426 : Card gx false := ⟨Group369.side30426,Group369.side30426_sound⟩
def t30427 : Card gx false := ⟨Group369.side30427,Group369.side30427_sound⟩
def t30428 : Card gx false := ⟨Group369.side30428,Group369.side30428_sound⟩
def t30429 : Card gx false := ⟨Group369.side30429,Group369.side30429_sound⟩
def t30430 : Card gx false := ⟨Group369.side30430,Group369.side30430_sound⟩
def t30431 : Card gx false := ⟨Group369.side30431,Group369.side30431_sound⟩
def t30432 : Card gx false := ⟨Group369.side30432,Group369.side30432_sound⟩
def t30433 : Card gx false := ⟨Group369.side30433,Group369.side30433_sound⟩
def t30434 : Card gx false := ⟨Group369.side30434,Group369.side30434_sound⟩
def t30435 : Card gx false := ⟨Group370.side30435,Group370.side30435_sound⟩
def t30436 : Card gx false := ⟨Group370.side30436,Group370.side30436_sound⟩
def t30437 : Card gx false := ⟨Group370.side30437,Group370.side30437_sound⟩
def t30438 : Card gx false := ⟨Group370.side30438,Group370.side30438_sound⟩
def t30439 : Card gx false := ⟨Group370.side30439,Group370.side30439_sound⟩
def t30440 : Card gx false := ⟨Group370.side30440,Group370.side30440_sound⟩
def t30441 : Card gx false := ⟨Group370.side30441,Group370.side30441_sound⟩
def t30442 : Card gx false := ⟨Group370.side30442,Group370.side30442_sound⟩
def t30443 : Card gx false := ⟨Group370.side30443,Group370.side30443_sound⟩
def t30444 : Card gx false := ⟨Group370.side30444,Group370.side30444_sound⟩
def t30445 : Card gy true := ⟨Group370.side30445,Group370.side30445_sound⟩
def t30446 : Card gx false := ⟨Group370.side30446,Group370.side30446_sound⟩
def t30447 : Card gy true := ⟨Group370.side30447,Group370.side30447_sound⟩
def t30448 : Card gx false := ⟨Group370.side30448,Group370.side30448_sound⟩
def t30449 : Card gx false := ⟨Group370.side30449,Group370.side30449_sound⟩
def t30450 : Card gx false := ⟨Group370.side30450,Group370.side30450_sound⟩
def t30451 : Card gx false := ⟨Group370.side30451,Group370.side30451_sound⟩
def t30452 : Card gx false := ⟨Group370.side30452,Group370.side30452_sound⟩
def t30453 : Card gx false := ⟨Group370.side30453,Group370.side30453_sound⟩
def t30454 : Card gx false := ⟨Group370.side30454,Group370.side30454_sound⟩
def t30455 : Card gx false := ⟨Group370.side30455,Group370.side30455_sound⟩
def t30456 : Card gx false := ⟨Group370.side30456,Group370.side30456_sound⟩
def t30457 : Card gx false := ⟨Group370.side30457,Group370.side30457_sound⟩
def t30458 : Card gy true := ⟨Group370.side30458,Group370.side30458_sound⟩
def t30459 : Card gy true := ⟨Group370.side30459,Group370.side30459_sound⟩
def t30460 : Card gx false := ⟨Group370.side30460,Group370.side30460_sound⟩
def t30461 : Card gx false := ⟨Group370.side30461,Group370.side30461_sound⟩
def t30462 : Card gy true := ⟨Group370.side30462,Group370.side30462_sound⟩
def t30463 : Card gx false := ⟨Group370.side30463,Group370.side30463_sound⟩
def t30464 : Card gx false := ⟨Group370.side30464,Group370.side30464_sound⟩
def t30465 : Card gy true := ⟨Group370.side30465,Group370.side30465_sound⟩
def t30466 : Card gx false := ⟨Group370.side30466,Group370.side30466_sound⟩
def t30467 : Card gx false := ⟨Group370.side30467,Group370.side30467_sound⟩
def t30468 : Card gx false := ⟨Group370.side30468,Group370.side30468_sound⟩
def t30469 : Card gy true := ⟨Group370.side30469,Group370.side30469_sound⟩
def t30470 : Card gx false := ⟨Group370.side30470,Group370.side30470_sound⟩
def t30471 : Card gy true := ⟨Group370.side30471,Group370.side30471_sound⟩
def t30472 : Card gy true := ⟨Group370.side30472,Group370.side30472_sound⟩
def t30473 : Card gx false := ⟨Group370.side30473,Group370.side30473_sound⟩
def t30474 : Card gx false := ⟨Group370.side30474,Group370.side30474_sound⟩
def t30475 : Card gx false := ⟨Group370.side30475,Group370.side30475_sound⟩
def t30476 : Card gx false := ⟨Group370.side30476,Group370.side30476_sound⟩
def t30477 : Card gx false := ⟨Group370.side30477,Group370.side30477_sound⟩
def t30478 : Card gx false := ⟨Group370.side30478,Group370.side30478_sound⟩
def t30479 : Card gx false := ⟨Group370.side30479,Group370.side30479_sound⟩
def t30480 : Card gx false := ⟨Group370.side30480,Group370.side30480_sound⟩
def t30481 : Card gx false := ⟨Group370.side30481,Group370.side30481_sound⟩
def t30482 : Card gx false := ⟨Group370.side30482,Group370.side30482_sound⟩
def t30483 : Card gx false := ⟨Group370.side30483,Group370.side30483_sound⟩
def t30484 : Card gx false := ⟨Group370.side30484,Group370.side30484_sound⟩
def t30485 : Card gx false := ⟨Group370.side30485,Group370.side30485_sound⟩
def t30486 : Card gx false := ⟨Group370.side30486,Group370.side30486_sound⟩
def t30487 : Card gx false := ⟨Group370.side30487,Group370.side30487_sound⟩
def t30488 : Card gx false := ⟨Group370.side30488,Group370.side30488_sound⟩
def t30489 : Card gx false := ⟨Group370.side30489,Group370.side30489_sound⟩
def t30490 : Card gx false := ⟨Group370.side30490,Group370.side30490_sound⟩
def t30491 : Card gx false := ⟨Group370.side30491,Group370.side30491_sound⟩
def t30492 : Card gx false := ⟨Group370.side30492,Group370.side30492_sound⟩
def t30493 : Card gx false := ⟨Group370.side30493,Group370.side30493_sound⟩
def t30494 : Card gx false := ⟨Group370.side30494,Group370.side30494_sound⟩
def t30495 : Card gy true := ⟨Group370.side30495,Group370.side30495_sound⟩
def t30496 : Card gx false := ⟨Group370.side30496,Group370.side30496_sound⟩
def t30497 : Card gx false := ⟨Group370.side30497,Group370.side30497_sound⟩
def t30498 : Card gy true := ⟨Group370.side30498,Group370.side30498_sound⟩
def t30499 : Card gx false := ⟨Group370.side30499,Group370.side30499_sound⟩
def t30500 : Card gx false := ⟨Group370.side30500,Group370.side30500_sound⟩
def t30501 : Card gx false := ⟨Group370.side30501,Group370.side30501_sound⟩
def t30502 : Card gy true := ⟨Group370.side30502,Group370.side30502_sound⟩
def t30503 : Card gx false := ⟨Group370.side30503,Group370.side30503_sound⟩
def t30504 : Card gx false := ⟨Group370.side30504,Group370.side30504_sound⟩
def t30505 : Card gx false := ⟨Group370.side30505,Group370.side30505_sound⟩
def t30506 : Card gx false := ⟨Group370.side30506,Group370.side30506_sound⟩
def t30507 : Card gx false := ⟨Group370.side30507,Group370.side30507_sound⟩
def t30508 : Card gx false := ⟨Group370.side30508,Group370.side30508_sound⟩
def t30509 : Card gx false := ⟨Group370.side30509,Group370.side30509_sound⟩
def t30510 : Card gx false := ⟨Group370.side30510,Group370.side30510_sound⟩
def t30511 : Card gx false := ⟨Group370.side30511,Group370.side30511_sound⟩
def t30512 : Card gx false := ⟨Group370.side30512,Group370.side30512_sound⟩
def t30513 : Card gx false := ⟨Group370.side30513,Group370.side30513_sound⟩
def t30514 : Card gx false := ⟨Group370.side30514,Group370.side30514_sound⟩
def t30515 : Card gx false := ⟨Group370.side30515,Group370.side30515_sound⟩
def t30516 : Card gx false := ⟨Group370.side30516,Group370.side30516_sound⟩
def t30517 : Card gx false := ⟨Group370.side30517,Group370.side30517_sound⟩
def t30518 : Card gx false := ⟨Group370.side30518,Group370.side30518_sound⟩
def t30519 : Card gx false := ⟨Group370.side30519,Group370.side30519_sound⟩
def t30520 : Card gx false := ⟨Group370.side30520,Group370.side30520_sound⟩
def t30521 : Card gx false := ⟨Group370.side30521,Group370.side30521_sound⟩
def t30522 : Card gx false := ⟨Group370.side30522,Group370.side30522_sound⟩
def t30523 : Card gx false := ⟨Group370.side30523,Group370.side30523_sound⟩
def t30524 : Card gx false := ⟨Group370.side30524,Group370.side30524_sound⟩
def t30525 : Card gx false := ⟨Group370.side30525,Group370.side30525_sound⟩
def t30526 : Card gx false := ⟨Group370.side30526,Group370.side30526_sound⟩
def t30527 : Card gx false := ⟨Group370.side30527,Group370.side30527_sound⟩
def t30528 : Card gx false := ⟨Group370.side30528,Group370.side30528_sound⟩
def t30529 : Card gx false := ⟨Group370.side30529,Group370.side30529_sound⟩
def t30530 : Card gx false := ⟨Group370.side30530,Group370.side30530_sound⟩
def t30531 : Card gx false := ⟨Group370.side30531,Group370.side30531_sound⟩
def t30532 : Card gx false := ⟨Group370.side30532,Group370.side30532_sound⟩
def t30533 : Card gx false := ⟨Group370.side30533,Group370.side30533_sound⟩
def t30534 : Card gx false := ⟨Group370.side30534,Group370.side30534_sound⟩
def t30535 : Card gx false := ⟨Group370.side30535,Group370.side30535_sound⟩
def t30536 : Card gx false := ⟨Group370.side30536,Group370.side30536_sound⟩
def t30537 : Card gy true := ⟨Group370.side30537,Group370.side30537_sound⟩
def t30538 : Card gy true := ⟨Group370.side30538,Group370.side30538_sound⟩
def t30539 : Card gx false := ⟨Group370.side30539,Group370.side30539_sound⟩
def t30540 : Card gx false := ⟨Group370.side30540,Group370.side30540_sound⟩
def t30541 : Card gx false := ⟨Group370.side30541,Group370.side30541_sound⟩
def t30542 : Card gx false := ⟨Group370.side30542,Group370.side30542_sound⟩
def t30543 : Card gx false := ⟨Group370.side30543,Group370.side30543_sound⟩
def t30544 : Card gx false := ⟨Group370.side30544,Group370.side30544_sound⟩
def t30545 : Card gx false := ⟨Group370.side30545,Group370.side30545_sound⟩
def t30546 : Card gx false := ⟨Group370.side30546,Group370.side30546_sound⟩
def t30547 : Card gx false := ⟨Group370.side30547,Group370.side30547_sound⟩
def t30548 : Card gx false := ⟨Group370.side30548,Group370.side30548_sound⟩
def t30549 : Card gx false := ⟨Group370.side30549,Group370.side30549_sound⟩
def t30550 : Card gx false := ⟨Group370.side30550,Group370.side30550_sound⟩
def t30551 : Card gx false := ⟨Group370.side30551,Group370.side30551_sound⟩
def t30552 : Card gx false := ⟨Group371.side30552,Group371.side30552_sound⟩
def t30553 : Card gx false := ⟨Group371.side30553,Group371.side30553_sound⟩
def t30554 : Card gx false := ⟨Group371.side30554,Group371.side30554_sound⟩
def t30555 : Card gx false := ⟨Group371.side30555,Group371.side30555_sound⟩
def t30556 : Card gx false := ⟨Group371.side30556,Group371.side30556_sound⟩
def t30557 : Card gx false := ⟨Group371.side30557,Group371.side30557_sound⟩
def t30558 : Card gx false := ⟨Group371.side30558,Group371.side30558_sound⟩
def t30559 : Card gx false := ⟨Group371.side30559,Group371.side30559_sound⟩
def t30560 : Card gx false := ⟨Group371.side30560,Group371.side30560_sound⟩
def t30561 : Card gx false := ⟨Group371.side30561,Group371.side30561_sound⟩
def t30562 : Card gx false := ⟨Group371.side30562,Group371.side30562_sound⟩
def t30563 : Card gy true := ⟨Group371.side30563,Group371.side30563_sound⟩
def t30564 : Card gx false := ⟨Group371.side30564,Group371.side30564_sound⟩
def t30565 : Card gx false := ⟨Group371.side30565,Group371.side30565_sound⟩
def t30566 : Card gx false := ⟨Group371.side30566,Group371.side30566_sound⟩
def t30567 : Card gx false := ⟨Group371.side30567,Group371.side30567_sound⟩
def t30568 : Card gx false := ⟨Group371.side30568,Group371.side30568_sound⟩
def t30569 : Card gx false := ⟨Group371.side30569,Group371.side30569_sound⟩
def t30570 : Card gx false := ⟨Group371.side30570,Group371.side30570_sound⟩
def t30571 : Card gx false := ⟨Group371.side30571,Group371.side30571_sound⟩
def t30572 : Card gx false := ⟨Group371.side30572,Group371.side30572_sound⟩
def t30573 : Card gx false := ⟨Group371.side30573,Group371.side30573_sound⟩
def t30574 : Card gx false := ⟨Group371.side30574,Group371.side30574_sound⟩
def t30575 : Card gx false := ⟨Group371.side30575,Group371.side30575_sound⟩
def t30576 : Card gx false := ⟨Group371.side30576,Group371.side30576_sound⟩
def t30577 : Card gx false := ⟨Group371.side30577,Group371.side30577_sound⟩
def t30578 : Card gx false := ⟨Group371.side30578,Group371.side30578_sound⟩
def t30579 : Card gx false := ⟨Group371.side30579,Group371.side30579_sound⟩
def t30580 : Card gx false := ⟨Group371.side30580,Group371.side30580_sound⟩
def t30581 : Card gx false := ⟨Group371.side30581,Group371.side30581_sound⟩
def t30582 : Card gy true := ⟨Group371.side30582,Group371.side30582_sound⟩
def t30583 : Card gy true := ⟨Group371.side30583,Group371.side30583_sound⟩
def t30584 : Card gx false := ⟨Group371.side30584,Group371.side30584_sound⟩
def t30585 : Card gx false := ⟨Group371.side30585,Group371.side30585_sound⟩
def t30586 : Card gx false := ⟨Group371.side30586,Group371.side30586_sound⟩
def t30587 : Card gx false := ⟨Group371.side30587,Group371.side30587_sound⟩
def t30588 : Card gx false := ⟨Group371.side30588,Group371.side30588_sound⟩
def t30589 : Card gx false := ⟨Group371.side30589,Group371.side30589_sound⟩
def t30590 : Card gx false := ⟨Group371.side30590,Group371.side30590_sound⟩
def t30591 : Card gx false := ⟨Group371.side30591,Group371.side30591_sound⟩
def t30592 : Card gx false := ⟨Group371.side30592,Group371.side30592_sound⟩
def t30593 : Card gx false := ⟨Group371.side30593,Group371.side30593_sound⟩
def t30594 : Card gx false := ⟨Group371.side30594,Group371.side30594_sound⟩
def t30595 : Card gx false := ⟨Group371.side30595,Group371.side30595_sound⟩
def t30596 : Card gx false := ⟨Group371.side30596,Group371.side30596_sound⟩
def t30597 : Card gx false := ⟨Group371.side30597,Group371.side30597_sound⟩
def t30598 : Card gx false := ⟨Group371.side30598,Group371.side30598_sound⟩
def t30599 : Card gy true := ⟨Group371.side30599,Group371.side30599_sound⟩
def t30600 : Card gy true := ⟨Group371.side30600,Group371.side30600_sound⟩
def t30601 : Card gx false := ⟨Group371.side30601,Group371.side30601_sound⟩
def t30602 : Card gx false := ⟨Group371.side30602,Group371.side30602_sound⟩
def t30603 : Card gx false := ⟨Group371.side30603,Group371.side30603_sound⟩
def t30604 : Card gx false := ⟨Group371.side30604,Group371.side30604_sound⟩
def t30605 : Card gx false := ⟨Group371.side30605,Group371.side30605_sound⟩
def t30606 : Card gx false := ⟨Group371.side30606,Group371.side30606_sound⟩
def t30607 : Card gx false := ⟨Group371.side30607,Group371.side30607_sound⟩
def t30608 : Card gx false := ⟨Group371.side30608,Group371.side30608_sound⟩
def t30609 : Card gx false := ⟨Group371.side30609,Group371.side30609_sound⟩
def t30610 : Card gx false := ⟨Group371.side30610,Group371.side30610_sound⟩
def t30611 : Card gx false := ⟨Group371.side30611,Group371.side30611_sound⟩
def t30612 : Card gx false := ⟨Group371.side30612,Group371.side30612_sound⟩
def t30613 : Card gx false := ⟨Group371.side30613,Group371.side30613_sound⟩
def t30614 : Card gx false := ⟨Group371.side30614,Group371.side30614_sound⟩
def t30615 : Card gx false := ⟨Group371.side30615,Group371.side30615_sound⟩
def t30616 : Card gx false := ⟨Group371.side30616,Group371.side30616_sound⟩
def t30617 : Card gx false := ⟨Group371.side30617,Group371.side30617_sound⟩
def t30618 : Card gx false := ⟨Group371.side30618,Group371.side30618_sound⟩
def t30619 : Card gx false := ⟨Group371.side30619,Group371.side30619_sound⟩
def t30620 : Card gx false := ⟨Group371.side30620,Group371.side30620_sound⟩
def t30621 : Card gx false := ⟨Group371.side30621,Group371.side30621_sound⟩
def t30622 : Card gx false := ⟨Group371.side30622,Group371.side30622_sound⟩
def t30623 : Card gx false := ⟨Group371.side30623,Group371.side30623_sound⟩
def t30624 : Card gx false := ⟨Group371.side30624,Group371.side30624_sound⟩
def t30625 : Card gx false := ⟨Group371.side30625,Group371.side30625_sound⟩
def t30626 : Card gx false := ⟨Group371.side30626,Group371.side30626_sound⟩
def t30627 : Card gx false := ⟨Group371.side30627,Group371.side30627_sound⟩
def t30628 : Card gx false := ⟨Group371.side30628,Group371.side30628_sound⟩
def t30629 : Card gy true := ⟨Group371.side30629,Group371.side30629_sound⟩
def t30630 : Card gy true := ⟨Group371.side30630,Group371.side30630_sound⟩
def t30631 : Card gx false := ⟨Group371.side30631,Group371.side30631_sound⟩
def t30632 : Card gx false := ⟨Group371.side30632,Group371.side30632_sound⟩
def t30633 : Card gx false := ⟨Group371.side30633,Group371.side30633_sound⟩
def t30634 : Card gx false := ⟨Group371.side30634,Group371.side30634_sound⟩
def t30635 : Card gx false := ⟨Group371.side30635,Group371.side30635_sound⟩
def t30636 : Card gx false := ⟨Group371.side30636,Group371.side30636_sound⟩
def t30637 : Card gx false := ⟨Group371.side30637,Group371.side30637_sound⟩
def t30638 : Card gx false := ⟨Group371.side30638,Group371.side30638_sound⟩
def t30639 : Card gx false := ⟨Group371.side30639,Group371.side30639_sound⟩
def t30640 : Card gx false := ⟨Group371.side30640,Group371.side30640_sound⟩
def t30641 : Card gy true := ⟨Group371.side30641,Group371.side30641_sound⟩
def t30642 : Card gy true := ⟨Group371.side30642,Group371.side30642_sound⟩
def t30643 : Card gx false := ⟨Group371.side30643,Group371.side30643_sound⟩
def t30644 : Card gx false := ⟨Group371.side30644,Group371.side30644_sound⟩
def t30645 : Card gx false := ⟨Group371.side30645,Group371.side30645_sound⟩
def t30646 : Card gx false := ⟨Group371.side30646,Group371.side30646_sound⟩
def t30647 : Card gx false := ⟨Group371.side30647,Group371.side30647_sound⟩
def t30648 : Card gx false := ⟨Group371.side30648,Group371.side30648_sound⟩
def t30649 : Card gx false := ⟨Group371.side30649,Group371.side30649_sound⟩
def t30650 : Card gx false := ⟨Group371.side30650,Group371.side30650_sound⟩
def t30651 : Card gx false := ⟨Group371.side30651,Group371.side30651_sound⟩
def t30652 : Card gx false := ⟨Group371.side30652,Group371.side30652_sound⟩
def t30653 : Card gx false := ⟨Group372.side30653,Group372.side30653_sound⟩
def t30654 : Card gx false := ⟨Group372.side30654,Group372.side30654_sound⟩
def t30655 : Card gx false := ⟨Group372.side30655,Group372.side30655_sound⟩
def t30656 : Card gx false := ⟨Group372.side30656,Group372.side30656_sound⟩
def t30657 : Card gy true := ⟨Group372.side30657,Group372.side30657_sound⟩
def t30658 : Card gy true := ⟨Group372.side30658,Group372.side30658_sound⟩
def t30659 : Card gx false := ⟨Group372.side30659,Group372.side30659_sound⟩
def t30660 : Card gx false := ⟨Group372.side30660,Group372.side30660_sound⟩
def t30661 : Card gx false := ⟨Group372.side30661,Group372.side30661_sound⟩
def t30662 : Card gx false := ⟨Group372.side30662,Group372.side30662_sound⟩
def t30663 : Card gx false := ⟨Group372.side30663,Group372.side30663_sound⟩
def t30664 : Card gx false := ⟨Group372.side30664,Group372.side30664_sound⟩
def t30665 : Card gx false := ⟨Group372.side30665,Group372.side30665_sound⟩
def t30666 : Card gx false := ⟨Group372.side30666,Group372.side30666_sound⟩
def t30667 : Card gx false := ⟨Group372.side30667,Group372.side30667_sound⟩
def t30668 : Card gx false := ⟨Group372.side30668,Group372.side30668_sound⟩
def t30669 : Card gx false := ⟨Group372.side30669,Group372.side30669_sound⟩
def t30670 : Card gx false := ⟨Group372.side30670,Group372.side30670_sound⟩
def t30671 : Card gx false := ⟨Group372.side30671,Group372.side30671_sound⟩
def t30672 : Card gy true := ⟨Group372.side30672,Group372.side30672_sound⟩
def t30673 : Card gy true := ⟨Group372.side30673,Group372.side30673_sound⟩
def t30674 : Card gy true := ⟨Group372.side30674,Group372.side30674_sound⟩
def t30675 : Card gy true := ⟨Group372.side30675,Group372.side30675_sound⟩
def t30676 : Card gy true := ⟨Group372.side30676,Group372.side30676_sound⟩
def t30677 : Card gy true := ⟨Group372.side30677,Group372.side30677_sound⟩
def t30678 : Card gx false := ⟨Group372.side30678,Group372.side30678_sound⟩
def t30679 : Card gx false := ⟨Group372.side30679,Group372.side30679_sound⟩
def t30680 : Card gy true := ⟨Group372.side30680,Group372.side30680_sound⟩
def t30681 : Card gy true := ⟨Group372.side30681,Group372.side30681_sound⟩
def t30682 : Card gy true := ⟨Group372.side30682,Group372.side30682_sound⟩
def t30683 : Card gy true := ⟨Group372.side30683,Group372.side30683_sound⟩
def t30684 : Card gx false := ⟨Group372.side30684,Group372.side30684_sound⟩
def t30685 : Card gx false := ⟨Group372.side30685,Group372.side30685_sound⟩
def t30686 : Card gx false := ⟨Group372.side30686,Group372.side30686_sound⟩
def t30687 : Card gx false := ⟨Group372.side30687,Group372.side30687_sound⟩
def t30688 : Card gx false := ⟨Group372.side30688,Group372.side30688_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.right false 206250000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t30134 t30135)
(.stop 63 t30136 t30135))
(.right false 309375000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t30134 t30137)
(.stop 63 t30136 t30137))
(.left false 125000000000000000000000000
(.stop 63 t30134 t30138)
(.right true 213750000000000000000000000
(.stop 63 t30136 t30140)
(.stop 95 t30136 t30139)))))
(.right false 206250000000000000000000000
(.left false 375000000000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t30141 t30142)
(.stop 63 t30141 t30143))
(.right false 103125000000000000000000000
(.stop 63 t30144 t30142)
(.left true 213750000000000000000000000
(.stop 63 t30146 t30143)
(.stop 95 t30145 t30143))))
(.left false 375000000000000000000000000
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t30150 t30137)
(.right true 213750000000000000000000000
(.stop 63 t30147 t30149)
(.stop 95 t30147 t30148)))
(.right true 213750000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t30150 t30140)
(.stop 95 t30147 t30140))
(.left true 213750000000000000000000000
(.stop 95 t30150 t30139)
(.left false 312500000000000000000000000
(.stop 95 t30151 t30139)
(.stop 95 t30152 t30139)))))
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.stop 95 t30146 t30137)
(.right true 213750000000000000000000000
(.stop 95 t30145 t30149)
(.right false 257812500000000000000000000
(.stop 95 t30145 t30153)
(.stop 95 t30145 t30154))))
(.left true 213750000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t30146 t30140)
(.stop 95 t30146 t30139))
(.right true 213750000000000000000000000
(.stop 95 t30145 t30140)
(.left false 437500000000000000000000000
(.stop 95 t30155 t30139)
(.stop 127 t30156 t30139))))))))
(.right false 618750000000000000000000000
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 515625000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t30134 t30158)
(.stop 63 t30134 t30157))
(.right true 213750000000000000000000000
(.stop 63 t30134 t30160)
(.stop 95 t30134 t30159)))
(.right false 515625000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t30136 t30158)
(.left false 187500000000000000000000000
(.stop 95 t30161 t30157)
(.stop 95 t30162 t30157)))
(.right true 213750000000000000000000000
(.stop 95 t30136 t30160)
(.left false 187500000000000000000000000
(.stop 95 t30161 t30159)
(.left true 213750000000000000000000000
(.stop 95 t30164 t30159)
(.stop 95 t30163 t30159))))))
(.left false 375000000000000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t30150 t30158)
(.stop 95 t30147 t30158))
(.left true 213750000000000000000000000
(.stop 95 t30150 t30160)
(.stop 159 t30147 t30160)))
(.right false 515625000000000000000000000
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t30166 t30157)
(.stop 95 t30165 t30157))
(.left false 312500000000000000000000000
(.stop 95 t30151 t30157)
(.stop 127 t30152 t30157)))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t30166 t30159)
(.stop 127 t30165 t30159))
(.left false 312500000000000000000000000
(.stop 127 t30151 t30159)
(.right false 567187500000000000000000000
(.stop 95 t30152 t30167)
(.stop 127 t30152 t30168))))))
(.right true 213750000000000000000000000
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t30146 t30158)
(.stop 95 t30146 t30160))
(.right false 515625000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t30145 t30176)
(.stop 95 t30145 t30175))
(.right true 124687500000000000000000000
(.stop 63 t30145 t30178)
(.stop 95 t30145 t30177))))
(.right false 515625000000000000000000000
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t30172 t30157)
(.stop 95 t30171 t30157))
(.left false 437500000000000000000000000
(.stop 159 t30155 t30157)
(.right false 464062500000000000000000000
(.stop 127 t30156 t30169)
(.stop 127 t30156 t30170))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t30172 t30159)
(.stop 127 t30171 t30159))
(.left false 437500000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t30155 t30174)
(.stop 127 t30155 t30173))
(.right true 267187500000000000000000000
(.stop 127 t30156 t30174)
(.stop 159 t30156 t30173))))))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t30134 t30183)
(.right false 721875000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t30179 t30180)
(.stop 95 t30181 t30180))
(.left false 62500000000000000000000000
(.stop 95 t30179 t30182)
(.stop 95 t30181 t30182))))
(.right true 213750000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t30136 t30186)
(.right true 124687500000000000000000000
(.stop 63 t30136 t30188)
(.stop 95 t30136 t30187)))
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.left true 213750000000000000000000000
(.stop 95 t30185 t30180)
(.stop 95 t30184 t30180))
(.left true 213750000000000000000000000
(.stop 95 t30164 t30180)
(.stop 127 t30163 t30180)))
(.left false 187500000000000000000000000
(.left true 213750000000000000000000000
(.stop 95 t30185 t30182)
(.stop 95 t30184 t30182))
(.left true 213750000000000000000000000
(.stop 95 t30164 t30182)
(.stop 127 t30163 t30182))))))
(.left false 375000000000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t30141 t30199)
(.left true 213750000000000000000000000
(.stop 95 t30150 t30198)
(.right false 721875000000000000000000000
(.stop 95 t30147 t30197)
(.stop 95 t30147 t30187))))
(.left true 213750000000000000000000000
(.right false 721875000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t30166 t30180)
(.left false 312500000000000000000000000
(.stop 95 t30195 t30180)
(.stop 95 t30196 t30180)))
(.left true 124687500000000000000000000
(.stop 95 t30166 t30182)
(.left false 312500000000000000000000000
(.stop 95 t30195 t30182)
(.stop 95 t30196 t30182))))
(.right false 721875000000000000000000000
(.left false 312500000000000000000000000
(.right false 670312500000000000000000000
(.stop 127 t30151 t30189)
(.stop 127 t30151 t30190))
(.right true 267187500000000000000000000
(.stop 95 t30152 t30192)
(.stop 127 t30152 t30191)))
(.left false 312500000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t30151 t30194)
(.stop 127 t30151 t30193))
(.right true 267187500000000000000000000
(.stop 127 t30152 t30194)
(.stop 159 t30152 t30193))))))
(.right true 213750000000000000000000000
(.left true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t30146 t30199)
(.stop 127 t30146 t30198))
(.right true 124687500000000000000000000
(.stop 95 t30145 t30199)
(.right false 721875000000000000000000000
(.stop 95 t30145 t30197)
(.stop 95 t30145 t30187))))
(.left true 213750000000000000000000000
(.right false 721875000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t30172 t30180)
(.stop 127 t30171 t30180))
(.left true 124687500000000000000000000
(.stop 95 t30172 t30182)
(.stop 127 t30171 t30182)))
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t30155 t30192)
(.stop 159 t30155 t30191))
(.right true 267187500000000000000000000
(.stop 127 t30156 t30192)
(.stop 159 t30156 t30191)))
(.left false 437500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t30155 t30194)
(.stop 159 t30155 t30193))
(.right true 267187500000000000000000000
(.stop 127 t30156 t30194)
(.stop 127 t30156 t30193))))))))))
(.right false 412500000000000000000000000
(.left false 750000000000000000000000000
(.right false 206250000000000000000000000
(.left false 625000000000000000000000000
(.right false 103125000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t30201 t30142)
(.stop 95 t30200 t30142))
(.left true 213750000000000000000000000
(.stop 63 t30201 t30143)
(.right false 154687500000000000000000000
(.stop 95 t30200 t30202)
(.stop 95 t30200 t30203))))
(.right false 103125000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t30205 t30142)
(.stop 95 t30204 t30142))
(.left true 213750000000000000000000000
(.stop 63 t30205 t30143)
(.right true 213750000000000000000000000
(.stop 95 t30204 t30208)
(.right false 154687500000000000000000000
(.stop 95 t30204 t30206)
(.stop 95 t30204 t30207))))))
(.right false 309375000000000000000000000
(.left false 625000000000000000000000000
(.left true 213750000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t30201 t30149)
(.stop 95 t30201 t30148))
(.right true 213750000000000000000000000
(.stop 127 t30200 t30149)
(.right false 257812500000000000000000000
(.stop 95 t30200 t30153)
(.stop 127 t30200 t30154))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t30214 t30137)
(.stop 95 t30213 t30137))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t30204 t30212)
(.stop 95 t30204 t30211))
(.right false 257812500000000000000000000
(.stop 127 t30204 t30153)
(.left false 687500000000000000000000000
(.stop 95 t30209 t30154)
(.stop 95 t30210 t30154))))))
(.left false 625000000000000000000000000
(.left true 213750000000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t30201 t30140)
(.left true 124687500000000000000000000
(.stop 63 t30222 t30139)
(.stop 95 t30221 t30139)))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t30200 t30220)
(.stop 95 t30200 t30219))
(.right false 360937500000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t30215 t30216)
(.stop 95 t30217 t30216))
(.left false 562500000000000000000000000
(.stop 127 t30215 t30218)
(.stop 127 t30217 t30218)))))
(.left true 213750000000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t30205 t30140)
(.left true 124687500000000000000000000
(.stop 63 t30214 t30139)
(.stop 95 t30213 t30139)))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t30204 t30220)
(.stop 95 t30204 t30219))
(.right false 360937500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t30209 t30216)
(.stop 127 t30210 t30216))
(.left false 687500000000000000000000000
(.stop 127 t30209 t30218)
(.stop 127 t30210 t30218))))))))
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.right false 103125000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t30224 t30142)
(.stop 95 t30223 t30142))
(.left true 213750000000000000000000000
(.stop 95 t30224 t30143)
(.right true 213750000000000000000000000
(.stop 95 t30223 t30208)
(.right false 154687500000000000000000000
(.stop 95 t30223 t30206)
(.stop 95 t30223 t30207)))))
(.left true 213750000000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t30228 t30142)
(.stop 95 t30228 t30143))
(.right false 103125000000000000000000000
(.stop 95 t30225 t30142)
(.right true 213750000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t30226 t30208)
(.stop 95 t30227 t30208))
(.right false 154687500000000000000000000
(.stop 95 t30225 t30206)
(.stop 127 t30225 t30207))))))
(.right false 309375000000000000000000000
(.left false 875000000000000000000000000
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t30232 t30137)
(.stop 95 t30231 t30137))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t30223 t30212)
(.stop 127 t30223 t30211))
(.right false 257812500000000000000000000
(.stop 127 t30223 t30153)
(.left false 812500000000000000000000000
(.stop 95 t30229 t30154)
(.stop 127 t30230 t30154)))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t30234 t30137)
(.stop 127 t30233 t30137))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t30225 t30212)
(.left false 937500000000000000000000000
(.stop 95 t30226 t30211)
(.stop 95 t30227 t30211)))
(.right false 257812500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t30226 t30153)
(.stop 95 t30227 t30153))
(.left false 937500000000000000000000000
(.stop 127 t30226 t30154)
(.stop 95 t30227 t30154))))))
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t30224 t30140)
(.left true 124687500000000000000000000
(.stop 63 t30232 t30139)
(.stop 95 t30231 t30139)))
(.right true 213750000000000000000000000
(.stop 95 t30228 t30140)
(.left true 124687500000000000000000000
(.stop 63 t30234 t30139)
(.stop 95 t30233 t30139))))
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t30223 t30220)
(.stop 127 t30223 t30219))
(.right false 360937500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t30229 t30216)
(.stop 127 t30230 t30216))
(.left true 267187500000000000000000000
(.stop 127 t30238 t30218)
(.right true 267187500000000000000000000
(.stop 127 t30235 t30237)
(.stop 127 t30235 t30236)))))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t30225 t30220)
(.stop 127 t30225 t30219))
(.right false 360937500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t30226 t30216)
(.stop 127 t30227 t30216))
(.left true 267187500000000000000000000
(.stop 127 t30240 t30218)
(.stop 159 t30239 t30218)))))))))
(.left false 750000000000000000000000000
(.right false 618750000000000000000000000
(.left true 213750000000000000000000000
(.right true 213750000000000000000000000
(.left false 625000000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t30201 t30158)
(.stop 95 t30201 t30160))
(.right false 515625000000000000000000000
(.stop 95 t30205 t30158)
(.left true 124687500000000000000000000
(.stop 63 t30214 t30160)
(.stop 95 t30213 t30160))))
(.right false 515625000000000000000000000
(.left false 625000000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t30222 t30157)
(.stop 95 t30221 t30157))
(.left true 124687500000000000000000000
(.stop 95 t30214 t30157)
(.stop 95 t30213 t30157)))
(.left false 625000000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t30222 t30159)
(.stop 95 t30221 t30159))
(.left true 124687500000000000000000000
(.stop 95 t30214 t30159)
(.stop 95 t30213 t30159)))))
(.right true 213750000000000000000000000
(.left false 625000000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t30200 t30251)
(.right false 515625000000000000000000000
(.stop 95 t30200 t30175)
(.stop 95 t30200 t30177)))
(.right true 124687500000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t30204 t30176)
(.stop 95 t30204 t30178))
(.right false 515625000000000000000000000
(.stop 95 t30204 t30175)
(.stop 95 t30204 t30177))))
(.left false 625000000000000000000000000
(.right false 515625000000000000000000000
(.left false 562500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t30215 t30242)
(.stop 159 t30215 t30241))
(.right true 267187500000000000000000000
(.stop 127 t30217 t30242)
(.left true 267187500000000000000000000
(.stop 127 t30244 t30241)
(.stop 127 t30243 t30241))))
(.right true 267187500000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t30215 t30174)
(.stop 127 t30217 t30174))
(.left true 267187500000000000000000000
(.stop 159 t30246 t30173)
(.left false 562500000000000000000000000
(.stop 127 t30245 t30173)
(.stop 127 t30243 t30173)))))
(.right false 515625000000000000000000000
(.left true 267187500000000000000000000
(.right false 464062500000000000000000000
(.stop 127 t30250 t30169)
(.stop 127 t30250 t30170))
(.right true 267187500000000000000000000
(.stop 159 t30247 t30242)
(.right false 464062500000000000000000000
(.stop 127 t30247 t30248)
(.stop 127 t30247 t30249))))
(.right true 267187500000000000000000000
(.stop 255 t30204 t30174)
(.left true 267187500000000000000000000
(.stop 127 t30250 t30173)
(.stop 159 t30247 t30173)))))))
(.left true 213750000000000000000000000
(.right true 213750000000000000000000000
(.left false 625000000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t30201 t30199)
(.right false 721875000000000000000000000
(.stop 95 t30201 t30197)
(.stop 95 t30201 t30187)))
(.right true 124687500000000000000000000
(.stop 63 t30205 t30199)
(.left true 124687500000000000000000000
(.stop 63 t30214 t30198)
(.stop 95 t30213 t30198))))
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t30222 t30180)
(.stop 95 t30214 t30180))
(.left false 625000000000000000000000000
(.stop 95 t30222 t30182)
(.stop 95 t30214 t30182)))
(.left false 625000000000000000000000000
(.right false 721875000000000000000000000
(.stop 127 t30221 t30180)
(.stop 127 t30221 t30182))
(.right false 721875000000000000000000000
(.stop 127 t30213 t30180)
(.stop 127 t30213 t30182)))))
(.right true 213750000000000000000000000
(.left false 625000000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t30200 t30199)
(.right false 721875000000000000000000000
(.stop 95 t30200 t30197)
(.stop 95 t30200 t30187)))
(.right true 124687500000000000000000000
(.stop 95 t30204 t30199)
(.right false 721875000000000000000000000
(.stop 95 t30204 t30197)
(.stop 95 t30204 t30187))))
(.left false 625000000000000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t30215 t30192)
(.stop 127 t30217 t30192))
(.left true 267187500000000000000000000
(.stop 159 t30246 t30191)
(.stop 191 t30252 t30191)))
(.right true 267187500000000000000000000
(.stop 255 t30200 t30194)
(.left true 267187500000000000000000000
(.stop 127 t30246 t30193)
(.stop 159 t30252 t30193))))
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 159 t30204 t30192)
(.left true 267187500000000000000000000
(.stop 127 t30250 t30191)
(.stop 159 t30247 t30191)))
(.right true 267187500000000000000000000
(.stop 159 t30204 t30194)
(.left true 267187500000000000000000000
(.stop 127 t30250 t30193)
(.stop 127 t30247 t30193))))))))
(.right false 618750000000000000000000000
(.right true 213750000000000000000000000
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right false 515625000000000000000000000
(.stop 127 t30224 t30158)
(.left true 124687500000000000000000000
(.stop 63 t30232 t30160)
(.stop 95 t30231 t30160)))
(.right false 515625000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t30234 t30158)
(.stop 95 t30233 t30158))
(.left true 124687500000000000000000000
(.stop 63 t30234 t30160)
(.stop 95 t30233 t30160))))
(.left false 875000000000000000000000000
(.right true 124687500000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t30223 t30176)
(.stop 95 t30223 t30178))
(.right false 515625000000000000000000000
(.stop 127 t30223 t30175)
(.stop 95 t30223 t30177)))
(.right true 124687500000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t30225 t30176)
(.stop 95 t30225 t30178))
(.right false 515625000000000000000000000
(.stop 127 t30225 t30175)
(.stop 95 t30225 t30177)))))
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 875000000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t30232 t30157)
(.stop 95 t30231 t30157))
(.left true 124687500000000000000000000
(.stop 95 t30234 t30157)
(.stop 95 t30233 t30157)))
(.left false 875000000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t30232 t30159)
(.stop 95 t30231 t30159))
(.left true 124687500000000000000000000
(.stop 95 t30234 t30159)
(.stop 95 t30233 t30159))))
(.right false 515625000000000000000000000
(.left false 875000000000000000000000000
(.left true 267187500000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t30238 t30242)
(.stop 159 t30238 t30241))
(.right true 267187500000000000000000000
(.stop 159 t30235 t30242)
(.right false 464062500000000000000000000
(.stop 127 t30235 t30248)
(.stop 127 t30235 t30249))))
(.left true 267187500000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t30240 t30242)
(.stop 127 t30240 t30241))
(.right true 267187500000000000000000000
(.stop 127 t30239 t30242)
(.stop 191 t30239 t30241))))
(.left false 875000000000000000000000000
(.right true 267187500000000000000000000
(.stop 159 t30223 t30174)
(.left true 267187500000000000000000000
(.stop 127 t30238 t30173)
(.stop 159 t30235 t30173)))
(.right true 267187500000000000000000000
(.stop 127 t30225 t30174)
(.left true 267187500000000000000000000
(.stop 127 t30240 t30173)
(.stop 127 t30239 t30173)))))))
(.left true 213750000000000000000000000
(.right true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t30224 t30199)
(.left true 124687500000000000000000000
(.stop 63 t30232 t30198)
(.stop 95 t30231 t30198)))
(.right true 124687500000000000000000000
(.stop 95 t30228 t30199)
(.left true 124687500000000000000000000
(.stop 63 t30234 t30198)
(.stop 95 t30233 t30198))))
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t30232 t30180)
(.stop 95 t30234 t30180))
(.left false 875000000000000000000000000
(.stop 95 t30232 t30182)
(.stop 127 t30234 t30182)))
(.left false 875000000000000000000000000
(.right false 721875000000000000000000000
(.stop 127 t30231 t30180)
(.stop 127 t30231 t30182))
(.right false 721875000000000000000000000
(.stop 127 t30233 t30180)
(.stop 127 t30233 t30182)))))
(.right true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right true 124687500000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t30223 t30253)
(.stop 95 t30223 t30188))
(.right false 721875000000000000000000000
(.stop 95 t30223 t30197)
(.stop 95 t30223 t30187)))
(.right true 124687500000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t30225 t30253)
(.stop 95 t30225 t30188))
(.right false 721875000000000000000000000
(.stop 95 t30225 t30197)
(.stop 95 t30225 t30187))))
(.left false 875000000000000000000000000
(.right true 267187500000000000000000000
(.right false 721875000000000000000000000
(.stop 127 t30223 t30192)
(.stop 127 t30223 t30194))
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t30238 t30191)
(.stop 127 t30235 t30191))
(.left true 267187500000000000000000000
(.stop 127 t30238 t30193)
(.stop 127 t30235 t30193))))
(.right true 267187500000000000000000000
(.right false 721875000000000000000000000
(.stop 127 t30225 t30192)
(.stop 127 t30225 t30194))
(.left true 267187500000000000000000000
(.right false 721875000000000000000000000
(.stop 127 t30240 t30191)
(.stop 127 t30240 t30193))
(.right false 721875000000000000000000000
(.stop 127 t30239 t30191)
(.stop 127 t30239 t30193)))))))))))

theorem tree11_ok : Route.test 92 359 62353813137495 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.right false 206250000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t30134 t30254)
(.stop 63 t30136 t30254))
(.right false 309375000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t30134 t30255)
(.stop 63 t30136 t30255))
(.left false 125000000000000000000000000
(.stop 63 t30134 t30256)
(.left false 187500000000000000000000000
(.stop 63 t30161 t30256)
(.stop 95 t30162 t30256)))))
(.right false 206250000000000000000000000
(.left false 375000000000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t30141 t30257)
(.stop 63 t30141 t30258))
(.right false 103125000000000000000000000
(.stop 95 t30144 t30257)
(.left true 213750000000000000000000000
(.stop 63 t30146 t30258)
(.stop 95 t30145 t30258))))
(.left false 375000000000000000000000000
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t30150 t30255)
(.stop 95 t30147 t30255))
(.left true 213750000000000000000000000
(.stop 95 t30150 t30256)
(.left false 312500000000000000000000000
(.stop 95 t30151 t30256)
(.stop 127 t30152 t30256))))
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.stop 95 t30146 t30255)
(.right false 257812500000000000000000000
(.stop 95 t30145 t30259)
(.stop 127 t30145 t30260)))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t30172 t30256)
(.stop 95 t30171 t30256))
(.right false 360937500000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t30155 t30261)
(.stop 95 t30156 t30261))
(.left false 437500000000000000000000000
(.stop 127 t30155 t30262)
(.stop 127 t30156 t30262))))))))
(.right false 618750000000000000000000000
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t30134 t30263)
(.left false 62500000000000000000000000
(.stop 95 t30179 t30264)
(.stop 95 t30181 t30264)))
(.right false 515625000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t30161 t30263)
(.left true 213750000000000000000000000
(.stop 95 t30164 t30263)
(.stop 95 t30163 t30263)))
(.left false 187500000000000000000000000
(.right false 567187500000000000000000000
(.stop 95 t30161 t30265)
(.left true 213750000000000000000000000
(.stop 95 t30185 t30266)
(.stop 95 t30184 t30266)))
(.left true 213750000000000000000000000
(.right false 567187500000000000000000000
(.stop 95 t30164 t30265)
(.stop 95 t30164 t30266))
(.right false 567187500000000000000000000
(.stop 95 t30163 t30265)
(.stop 159 t30163 t30266))))))
(.left false 375000000000000000000000000
(.right false 515625000000000000000000000
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t30166 t30263)
(.left false 312500000000000000000000000
(.stop 95 t30195 t30263)
(.stop 95 t30196 t30263)))
(.left false 312500000000000000000000000
(.right false 464062500000000000000000000
(.stop 95 t30151 t30267)
(.stop 95 t30151 t30268))
(.right false 464062500000000000000000000
(.stop 127 t30152 t30267)
(.stop 127 t30152 t30268))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t30166 t30264)
(.left false 312500000000000000000000000
(.stop 127 t30195 t30264)
(.stop 127 t30196 t30264)))
(.left false 312500000000000000000000000
(.right false 567187500000000000000000000
(.stop 127 t30151 t30265)
(.left false 281250000000000000000000000
(.stop 127 t30269 t30266)
(.stop 159 t30270 t30266)))
(.right false 567187500000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t30272 t30265)
(.stop 159 t30271 t30265))
(.left true 267187500000000000000000000
(.stop 159 t30272 t30266)
(.stop 255 t30271 t30266))))))
(.right false 515625000000000000000000000
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t30172 t30263)
(.right false 464062500000000000000000000
(.stop 95 t30171 t30267)
(.stop 95 t30171 t30268)))
(.left false 437500000000000000000000000
(.right false 464062500000000000000000000
(.stop 127 t30155 t30267)
(.stop 191 t30155 t30268))
(.right false 464062500000000000000000000
(.stop 255 t30156 t30267)
(.left true 267187500000000000000000000
(.stop 127 t30274 t30268)
(.stop 159 t30273 t30268)))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t30172 t30264)
(.left false 437500000000000000000000000
(.stop 159 t30277 t30264)
(.stop 127 t30278 t30264)))
(.left false 437500000000000000000000000
(.right false 567187500000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t30276 t30265)
(.stop 159 t30275 t30265))
(.left true 267187500000000000000000000
(.stop 159 t30276 t30266)
(.stop 159 t30275 t30266)))
(.left true 267187500000000000000000000
(.right false 567187500000000000000000000
(.stop 127 t30274 t30265)
(.stop 159 t30274 t30266))
(.right false 567187500000000000000000000
(.stop 159 t30273 t30265)
(.stop 159 t30273 t30266))))))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 721875000000000000000000000
(.left false 62500000000000000000000000
(.right false 670312500000000000000000000
(.stop 95 t30179 t30279)
(.stop 95 t30179 t30280))
(.right false 670312500000000000000000000
(.stop 95 t30181 t30279)
(.left true 213750000000000000000000000
(.stop 95 t30282 t30280)
(.stop 127 t30281 t30280))))
(.left false 62500000000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t30179 t30283)
(.left false 31250000000000000000000000
(.stop 95 t30284 t30285)
(.stop 95 t30286 t30285)))
(.right false 773437500000000000000000000
(.left true 213750000000000000000000000
(.stop 127 t30282 t30283)
(.left false 93750000000000000000000000
(.stop 95 t30287 t30283)
(.right true 298750000000000000000000000
(.stop 95 t30288 t30289)
(.stop 127 t30288 t30290))))
(.left true 213750000000000000000000000
(.left false 93750000000000000000000000
(.stop 95 t30296 t30285)
(.left true 124687500000000000000000000
(.stop 95 t30298 t30285)
(.stop 95 t30297 t30285)))
(.left false 93750000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30287 t30291)
(.stop 127 t30287 t30292))
(.right true 298750000000000000000000000
(.stop 95 t30288 t30291)
(.right false 799218750000000000000000000
(.stop 127 t30288 t30293)
(.right true 315937500000000000000000000
(.stop 95 t30288 t30294)
(.stop 127 t30288 t30295)))))))))
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.left true 213750000000000000000000000
(.right false 670312500000000000000000000
(.stop 95 t30185 t30279)
(.left true 124687500000000000000000000
(.stop 95 t30304 t30280)
(.stop 95 t30303 t30280)))
(.right false 670312500000000000000000000
(.left false 156250000000000000000000000
(.stop 95 t30299 t30279)
(.stop 127 t30300 t30279))
(.left false 156250000000000000000000000
(.stop 127 t30299 t30280)
(.right true 298750000000000000000000000
(.stop 95 t30300 t30301)
(.stop 159 t30300 t30302)))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t30310 t30311)
(.right false 670312500000000000000000000
(.stop 95 t30309 t30279)
(.stop 127 t30309 t30280)))
(.right false 670312500000000000000000000
(.left false 218750000000000000000000000
(.stop 127 t30305 t30279)
(.stop 159 t30306 t30279))
(.left false 218750000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30305 t30301)
(.right false 696093750000000000000000000
(.stop 127 t30305 t30307)
(.stop 127 t30305 t30308)))
(.right true 298750000000000000000000000
(.stop 95 t30306 t30301)
(.right false 696093750000000000000000000
(.stop 127 t30306 t30307)
(.stop 255 t30306 t30308)))))))
(.left false 187500000000000000000000000
(.left true 213750000000000000000000000
(.right false 773437500000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t30304 t30283)
(.stop 127 t30303 t30283))
(.left true 124687500000000000000000000
(.stop 95 t30304 t30285)
(.left false 156250000000000000000000000
(.stop 127 t30328 t30285)
(.stop 127 t30329 t30285))))
(.right false 773437500000000000000000000
(.left false 156250000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30299 t30289)
(.right false 747656250000000000000000000
(.stop 127 t30299 t30312)
(.stop 127 t30299 t30313)))
(.right true 298750000000000000000000000
(.stop 95 t30300 t30289)
(.right false 747656250000000000000000000
(.stop 159 t30300 t30312)
(.right true 315937500000000000000000000
(.stop 95 t30300 t30314)
(.left false 171875000000000000000000000
(.stop 127 t30315 t30316)
(.stop 127 t30317 t30316))))))
(.left false 156250000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30299 t30291)
(.right false 799218750000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t30299 t30318)
(.left false 140625000000000000000000000
(.stop 127 t30319 t30320)
(.stop 127 t30321 t30320)))
(.right true 315937500000000000000000000
(.stop 95 t30299 t30294)
(.left false 140625000000000000000000000
(.stop 127 t30319 t30295)
(.left true 267187500000000000000000000
(.stop 127 t30323 t30295)
(.stop 127 t30322 t30295))))))
(.right true 298750000000000000000000000
(.stop 95 t30300 t30291)
(.right false 799218750000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t30300 t30318)
(.left false 171875000000000000000000000
(.stop 159 t30315 t30320)
(.left true 267187500000000000000000000
(.stop 127 t30325 t30320)
(.stop 127 t30324 t30320))))
(.right true 315937500000000000000000000
(.stop 95 t30300 t30294)
(.left false 171875000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t30327 t30295)
(.stop 159 t30326 t30295))
(.left true 267187500000000000000000000
(.stop 127 t30325 t30295)
(.stop 159 t30324 t30295)))))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t30310 t30283)
(.stop 95 t30310 t30285))
(.right false 773437500000000000000000000
(.left false 218750000000000000000000000
(.stop 127 t30339 t30283)
(.stop 127 t30340 t30283))
(.left false 218750000000000000000000000
(.stop 127 t30339 t30285)
(.stop 127 t30340 t30285))))
(.right false 773437500000000000000000000
(.left false 218750000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30305 t30289)
(.right false 747656250000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t30305 t30330)
(.stop 159 t30305 t30331))
(.right true 315937500000000000000000000
(.stop 95 t30305 t30314)
(.left true 267187500000000000000000000
(.stop 127 t30333 t30316)
(.stop 159 t30332 t30316)))))
(.right true 298750000000000000000000000
(.stop 95 t30306 t30289)
(.right false 747656250000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t30335 t30312)
(.stop 159 t30334 t30312))
(.left true 267187500000000000000000000
(.stop 127 t30335 t30313)
(.right true 315937500000000000000000000
(.stop 95 t30334 t30314)
(.stop 159 t30334 t30316))))))
(.left false 218750000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30305 t30291)
(.right false 799218750000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t30305 t30318)
(.left true 267187500000000000000000000
(.stop 127 t30333 t30320)
(.left false 203125000000000000000000000
(.stop 127 t30336 t30320)
(.stop 159 t30337 t30320))))
(.left true 267187500000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t30333 t30294)
(.stop 127 t30333 t30295))
(.right true 315937500000000000000000000
(.stop 95 t30332 t30294)
(.left false 203125000000000000000000000
(.stop 159 t30336 t30295)
(.stop 159 t30337 t30295))))))
(.right true 298750000000000000000000000
(.stop 95 t30306 t30291)
(.left true 267187500000000000000000000
(.right false 799218750000000000000000000
(.stop 159 t30335 t30293)
(.stop 159 t30335 t30338))
(.right false 799218750000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t30334 t30318)
(.stop 191 t30334 t30320))
(.right true 315937500000000000000000000
(.stop 127 t30334 t30294)
(.stop 191 t30334 t30295)))))))))))
(.left false 375000000000000000000000000
(.left true 213750000000000000000000000
(.right false 721875000000000000000000000
(.left true 124687500000000000000000000
(.right false 670312500000000000000000000
(.stop 95 t30166 t30279)
(.left false 312500000000000000000000000
(.stop 95 t30351 t30280)
(.stop 95 t30352 t30280)))
(.left false 312500000000000000000000000
(.right false 670312500000000000000000000
(.stop 95 t30195 t30279)
(.stop 127 t30195 t30280))
(.right false 670312500000000000000000000
(.stop 127 t30196 t30279)
(.stop 127 t30196 t30280))))
(.left true 124687500000000000000000000
(.right false 773437500000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t30351 t30283)
(.stop 95 t30352 t30283))
(.left false 312500000000000000000000000
(.stop 95 t30351 t30285)
(.stop 95 t30352 t30285)))
(.left false 312500000000000000000000000
(.right false 773437500000000000000000000
(.stop 159 t30195 t30283)
(.left true 173671875000000000000000000
(.stop 127 t30354 t30285)
(.stop 127 t30353 t30285)))
(.right false 773437500000000000000000000
(.stop 127 t30196 t30283)
(.stop 127 t30196 t30285)))))
(.right false 721875000000000000000000000
(.left false 312500000000000000000000000
(.right false 670312500000000000000000000
(.left false 281250000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30269 t30341)
(.stop 159 t30269 t30342))
(.left true 267187500000000000000000000
(.stop 127 t30344 t30279)
(.stop 159 t30343 t30279)))
(.left false 281250000000000000000000000
(.left true 267187500000000000000000000
(.stop 159 t30346 t30280)
(.right true 298750000000000000000000000
(.stop 95 t30345 t30301)
(.stop 191 t30345 t30302)))
(.left true 267187500000000000000000000
(.stop 159 t30344 t30280)
(.stop 191 t30343 t30280))))
(.right false 670312500000000000000000000
(.left true 267187500000000000000000000
(.stop 191 t30272 t30279)
(.left false 343750000000000000000000000
(.stop 159 t30347 t30279)
(.stop 159 t30348 t30279)))
(.left true 267187500000000000000000000
(.left false 343750000000000000000000000
(.stop 127 t30349 t30280)
(.stop 127 t30350 t30280))
(.left false 343750000000000000000000000
(.stop 159 t30347 t30280)
(.stop 159 t30348 t30280)))))
(.left false 312500000000000000000000000
(.right false 773437500000000000000000000
(.left false 281250000000000000000000000
(.left true 267187500000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30346 t30289)
(.stop 159 t30346 t30290))
(.right true 298750000000000000000000000
(.stop 95 t30345 t30289)
(.right false 747656250000000000000000000
(.stop 159 t30345 t30312)
(.stop 159 t30345 t30313))))
(.left true 267187500000000000000000000
(.stop 159 t30344 t30283)
(.stop 255 t30343 t30283)))
(.left false 281250000000000000000000000
(.left true 267187500000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30346 t30291)
(.stop 159 t30346 t30292))
(.right true 298750000000000000000000000
(.stop 95 t30345 t30291)
(.right false 799218750000000000000000000
(.stop 159 t30345 t30293)
(.stop 191 t30345 t30338))))
(.left true 267187500000000000000000000
(.stop 159 t30344 t30285)
(.stop 255 t30343 t30285))))
(.right false 773437500000000000000000000
(.left true 267187500000000000000000000
(.left false 343750000000000000000000000
(.stop 159 t30349 t30283)
(.stop 127 t30350 t30283))
(.left false 343750000000000000000000000
(.stop 159 t30347 t30283)
(.stop 159 t30348 t30283)))
(.left true 267187500000000000000000000
(.left false 343750000000000000000000000
(.stop 159 t30349 t30285)
(.stop 127 t30350 t30285))
(.left false 343750000000000000000000000
(.stop 159 t30347 t30285)
(.stop 159 t30348 t30285)))))))
(.left true 213750000000000000000000000
(.right false 721875000000000000000000000
(.left true 124687500000000000000000000
(.right false 670312500000000000000000000
(.stop 95 t30172 t30279)
(.stop 127 t30172 t30280))
(.left false 437500000000000000000000000
(.right false 670312500000000000000000000
(.stop 127 t30277 t30279)
(.stop 127 t30277 t30280))
(.stop 159 t30278 t30311)))
(.left true 124687500000000000000000000
(.left true 66796875000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t30357 t30283)
(.stop 95 t30357 t30285))
(.right false 773437500000000000000000000
(.stop 95 t30356 t30283)
(.stop 127 t30356 t30285)))
(.left false 437500000000000000000000000
(.right false 773437500000000000000000000
(.stop 127 t30277 t30283)
(.stop 127 t30277 t30285))
(.right false 773437500000000000000000000
(.stop 127 t30278 t30283)
(.stop 127 t30278 t30285)))))
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.left true 267187500000000000000000000
(.right false 670312500000000000000000000
(.stop 159 t30276 t30279)
(.stop 159 t30276 t30280))
(.right false 670312500000000000000000000
(.stop 191 t30275 t30279)
(.stop 191 t30275 t30280)))
(.left true 267187500000000000000000000
(.right false 670312500000000000000000000
(.stop 159 t30274 t30279)
(.stop 159 t30274 t30280))
(.right false 670312500000000000000000000
(.stop 159 t30273 t30279)
(.stop 159 t30273 t30280))))
(.left false 437500000000000000000000000
(.left true 267187500000000000000000000
(.right false 773437500000000000000000000
(.stop 159 t30276 t30283)
(.stop 159 t30276 t30285))
(.right false 773437500000000000000000000
(.stop 191 t30275 t30283)
(.stop 159 t30275 t30285)))
(.left true 267187500000000000000000000
(.stop 255 t30274 t30355)
(.stop 255 t30273 t30355)))))))))
(.right false 412500000000000000000000000
(.left false 750000000000000000000000000
(.right false 206250000000000000000000000
(.left false 625000000000000000000000000
(.right false 103125000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t30201 t30257)
(.stop 95 t30200 t30257))
(.left true 213750000000000000000000000
(.stop 63 t30201 t30258)
(.right false 154687500000000000000000000
(.stop 95 t30200 t30358)
(.stop 95 t30200 t30359))))
(.right false 103125000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t30205 t30257)
(.stop 95 t30204 t30257))
(.left true 213750000000000000000000000
(.stop 63 t30205 t30258)
(.right false 154687500000000000000000000
(.stop 95 t30204 t30358)
(.left false 687500000000000000000000000
(.stop 95 t30209 t30359)
(.stop 95 t30210 t30359))))))
(.right false 309375000000000000000000000
(.left false 625000000000000000000000000
(.left true 213750000000000000000000000
(.stop 127 t30201 t30255)
(.right false 257812500000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t30215 t30259)
(.stop 95 t30217 t30259))
(.left false 562500000000000000000000000
(.stop 95 t30215 t30260)
(.stop 127 t30217 t30260))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t30214 t30255)
(.stop 95 t30213 t30255))
(.right false 257812500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t30209 t30259)
(.stop 159 t30210 t30259))
(.left false 687500000000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t30361 t30260)
(.stop 127 t30360 t30260))
(.left true 267187500000000000000000000
(.stop 95 t30363 t30260)
(.stop 159 t30362 t30260))))))
(.left true 213750000000000000000000000
(.left false 625000000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t30222 t30256)
(.stop 127 t30221 t30256))
(.left true 124687500000000000000000000
(.stop 63 t30214 t30256)
(.stop 127 t30213 t30256)))
(.left false 625000000000000000000000000
(.right false 360937500000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t30215 t30261)
(.left true 267187500000000000000000000
(.stop 95 t30244 t30261)
(.stop 127 t30243 t30261)))
(.left false 562500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t30364 t30262)
(.stop 127 t30245 t30262))
(.left true 267187500000000000000000000
(.stop 127 t30244 t30262)
(.stop 159 t30243 t30262))))
(.right false 360937500000000000000000000
(.left false 687500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t30361 t30261)
(.stop 159 t30360 t30261))
(.left true 267187500000000000000000000
(.stop 127 t30363 t30261)
(.stop 255 t30362 t30261)))
(.left false 687500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t30361 t30262)
(.stop 255 t30360 t30262))
(.left true 267187500000000000000000000
(.stop 127 t30363 t30262)
(.right true 298750000000000000000000000
(.stop 127 t30362 t30365)
(.stop 191 t30362 t30366)))))))))
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.right false 103125000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t30224 t30257)
(.right false 51562500000000000000000000
(.stop 95 t30223 t30367)
(.stop 95 t30223 t30368)))
(.left true 213750000000000000000000000
(.stop 95 t30224 t30258)
(.right false 154687500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t30229 t30358)
(.stop 95 t30230 t30358))
(.left false 812500000000000000000000000
(.stop 95 t30229 t30359)
(.stop 127 t30230 t30359)))))
(.right false 103125000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t30228 t30257)
(.left false 937500000000000000000000000
(.stop 95 t30226 t30257)
(.stop 95 t30227 t30257)))
(.left true 213750000000000000000000000
(.stop 95 t30228 t30258)
(.right false 154687500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t30226 t30358)
(.stop 95 t30227 t30358))
(.left false 937500000000000000000000000
(.right false 180468750000000000000000000
(.stop 95 t30226 t30369)
(.stop 127 t30226 t30370))
(.right false 180468750000000000000000000
(.stop 95 t30227 t30369)
(.stop 127 t30227 t30370)))))))
(.right false 309375000000000000000000000
(.left false 875000000000000000000000000
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t30232 t30255)
(.stop 95 t30231 t30255))
(.right false 257812500000000000000000000
(.left false 812500000000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t30372 t30259)
(.stop 127 t30371 t30259))
(.left true 267187500000000000000000000
(.stop 95 t30374 t30259)
(.stop 159 t30373 t30259)))
(.left false 812500000000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t30372 t30260)
(.right false 283593750000000000000000000
(.stop 127 t30371 t30375)
(.stop 127 t30371 t30376)))
(.left true 267187500000000000000000000
(.stop 127 t30374 t30260)
(.right false 283593750000000000000000000
(.stop 127 t30373 t30375)
(.stop 159 t30373 t30376))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t30234 t30255)
(.stop 95 t30233 t30255))
(.right false 257812500000000000000000000
(.left false 937500000000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t30378 t30259)
(.stop 191 t30377 t30259))
(.left true 267187500000000000000000000
(.stop 95 t30382 t30259)
(.right false 232031250000000000000000000
(.stop 127 t30379 t30380)
(.stop 127 t30379 t30381))))
(.left false 937500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t30378 t30260)
(.right false 283593750000000000000000000
(.stop 127 t30377 t30375)
(.stop 159 t30377 t30376)))
(.left true 267187500000000000000000000
(.stop 127 t30382 t30260)
(.right false 283593750000000000000000000
(.stop 127 t30379 t30375)
(.stop 159 t30379 t30376)))))))
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t30232 t30256)
(.right false 360937500000000000000000000
(.stop 95 t30231 t30261)
(.stop 95 t30231 t30262)))
(.left true 124687500000000000000000000
(.stop 95 t30234 t30256)
(.right false 360937500000000000000000000
(.stop 95 t30233 t30261)
(.stop 95 t30233 t30262))))
(.left false 875000000000000000000000000
(.right false 360937500000000000000000000
(.left false 812500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t30372 t30261)
(.right true 298750000000000000000000000
(.stop 127 t30371 t30383)
(.stop 191 t30371 t30384)))
(.left true 267187500000000000000000000
(.stop 127 t30374 t30261)
(.right true 298750000000000000000000000
(.stop 127 t30373 t30383)
(.stop 191 t30373 t30384))))
(.left true 267187500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t30372 t30262)
(.stop 159 t30374 t30262))
(.left false 812500000000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t30371 t30365)
(.stop 191 t30371 t30366))
(.right true 298750000000000000000000000
(.stop 127 t30373 t30365)
(.stop 255 t30373 t30366)))))
(.right false 360937500000000000000000000
(.left false 937500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t30378 t30261)
(.right true 298750000000000000000000000
(.stop 127 t30377 t30383)
(.stop 255 t30377 t30384)))
(.left true 267187500000000000000000000
(.stop 127 t30382 t30261)
(.right true 298750000000000000000000000
(.stop 127 t30379 t30383)
(.stop 191 t30379 t30384))))
(.left true 267187500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t30378 t30262)
(.stop 159 t30382 t30262))
(.left false 937500000000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t30377 t30365)
(.stop 191 t30377 t30366))
(.right true 298750000000000000000000000
(.stop 127 t30379 t30365)
(.stop 191 t30379 t30366))))))))))
(.left false 750000000000000000000000000
(.right false 618750000000000000000000000
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 625000000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t30222 t30263)
(.right false 464062500000000000000000000
(.stop 95 t30221 t30267)
(.stop 127 t30221 t30268)))
(.left true 124687500000000000000000000
(.stop 95 t30214 t30263)
(.right false 464062500000000000000000000
(.stop 95 t30213 t30267)
(.stop 127 t30213 t30268))))
(.left false 625000000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t30222 t30264)
(.right false 567187500000000000000000000
(.stop 127 t30221 t30265)
(.stop 127 t30221 t30266)))
(.left true 124687500000000000000000000
(.stop 95 t30214 t30264)
(.right false 567187500000000000000000000
(.stop 127 t30213 t30265)
(.stop 127 t30213 t30266)))))
(.right false 515625000000000000000000000
(.left false 625000000000000000000000000
(.right false 464062500000000000000000000
(.left false 562500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t30364 t30267)
(.stop 159 t30245 t30267))
(.left true 267187500000000000000000000
(.stop 127 t30244 t30267)
(.stop 191 t30243 t30267)))
(.left false 562500000000000000000000000
(.left true 267187500000000000000000000
(.stop 127 t30364 t30268)
(.stop 159 t30245 t30268))
(.left true 267187500000000000000000000
(.stop 127 t30244 t30268)
(.stop 191 t30243 t30268))))
(.left true 267187500000000000000000000
(.right false 464062500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t30361 t30267)
(.stop 159 t30363 t30267))
(.left false 687500000000000000000000000
(.stop 159 t30361 t30268)
(.stop 159 t30363 t30268)))
(.right false 464062500000000000000000000
(.left false 687500000000000000000000000
(.stop 255 t30360 t30267)
(.stop 255 t30362 t30267))
(.left false 687500000000000000000000000
(.stop 191 t30360 t30268)
(.stop 191 t30362 t30268)))))
(.left false 625000000000000000000000000
(.left true 267187500000000000000000000
(.left false 562500000000000000000000000
(.right false 567187500000000000000000000
(.stop 127 t30364 t30265)
(.stop 159 t30364 t30266))
(.right false 567187500000000000000000000
(.stop 159 t30244 t30265)
(.stop 127 t30244 t30266)))
(.left false 562500000000000000000000000
(.right false 567187500000000000000000000
(.stop 159 t30245 t30265)
(.stop 159 t30245 t30266))
(.right false 567187500000000000000000000
(.stop 159 t30243 t30265)
(.stop 159 t30243 t30266))))
(.left true 267187500000000000000000000
(.right false 567187500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t30361 t30265)
(.stop 127 t30363 t30265))
(.stop 255 t30250 t30266))
(.right false 567187500000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t30360 t30265)
(.stop 159 t30362 t30265))
(.left false 687500000000000000000000000
(.stop 159 t30360 t30266)
(.stop 159 t30362 t30266)))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.left false 625000000000000000000000000
(.left true 66796875000000000000000000
(.stop 95 t30394 t30311)
(.stop 95 t30393 t30311))
(.left true 66796875000000000000000000
(.stop 95 t30396 t30311)
(.stop 95 t30395 t30311)))
(.left false 625000000000000000000000000
(.left true 66796875000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t30394 t30283)
(.stop 95 t30394 t30285))
(.right false 773437500000000000000000000
(.stop 95 t30393 t30283)
(.stop 95 t30393 t30285)))
(.left true 66796875000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t30396 t30283)
(.stop 95 t30396 t30285))
(.stop 127 t30395 t30355))))
(.left false 625000000000000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t30387 t30311)
(.stop 127 t30388 t30311))
(.left true 173671875000000000000000000
(.stop 127 t30390 t30355)
(.stop 159 t30389 t30355)))
(.right false 721875000000000000000000000
(.left true 173671875000000000000000000
(.stop 127 t30392 t30311)
(.stop 127 t30391 t30311))
(.left true 173671875000000000000000000
(.stop 127 t30392 t30355)
(.stop 127 t30391 t30355)))))
(.left false 625000000000000000000000000
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.left false 562500000000000000000000000
(.stop 255 t30364 t30311)
(.stop 191 t30244 t30311))
(.left false 562500000000000000000000000
(.right false 670312500000000000000000000
(.stop 159 t30245 t30279)
(.stop 159 t30245 t30280))
(.stop 255 t30243 t30311)))
(.left true 267187500000000000000000000
(.left false 562500000000000000000000000
(.stop 191 t30364 t30355)
(.stop 159 t30244 t30355))
(.left false 562500000000000000000000000
(.stop 159 t30245 t30355)
(.stop 159 t30243 t30355))))
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.left false 687500000000000000000000000
(.stop 191 t30361 t30311)
(.stop 191 t30363 t30311))
(.left false 687500000000000000000000000
(.stop 191 t30360 t30311)
(.stop 191 t30362 t30311)))
(.left true 267187500000000000000000000
(.left true 244921875000000000000000000
(.stop 127 t30386 t30355)
(.stop 159 t30385 t30355))
(.stop 255 t30247 t30355))))))
(.right false 618750000000000000000000000
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 875000000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t30232 t30263)
(.right false 464062500000000000000000000
(.stop 95 t30231 t30267)
(.stop 127 t30231 t30268)))
(.left true 124687500000000000000000000
(.stop 95 t30234 t30263)
(.right false 464062500000000000000000000
(.stop 95 t30233 t30267)
(.stop 127 t30233 t30268))))
(.left false 875000000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t30232 t30264)
(.left true 173671875000000000000000000
(.stop 95 t30398 t30264)
(.stop 127 t30397 t30264)))
(.left true 124687500000000000000000000
(.stop 95 t30234 t30264)
(.left true 173671875000000000000000000
(.stop 95 t30400 t30264)
(.stop 127 t30399 t30264)))))
(.right false 515625000000000000000000000
(.left false 875000000000000000000000000
(.left true 267187500000000000000000000
(.right false 464062500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t30372 t30267)
(.stop 159 t30374 t30267))
(.left false 812500000000000000000000000
(.stop 159 t30372 t30268)
(.stop 159 t30374 t30268)))
(.right false 464062500000000000000000000
(.left false 812500000000000000000000000
(.stop 319 t30371 t30267)
(.stop 255 t30373 t30267))
(.left false 812500000000000000000000000
(.stop 191 t30371 t30268)
(.stop 191 t30373 t30268))))
(.left true 267187500000000000000000000
(.right false 464062500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t30378 t30267)
(.stop 159 t30382 t30267))
(.left false 937500000000000000000000000
(.stop 127 t30378 t30268)
(.stop 127 t30382 t30268)))
(.right false 464062500000000000000000000
(.left false 937500000000000000000000000
(.stop 255 t30377 t30267)
(.stop 191 t30379 t30267))
(.left false 937500000000000000000000000
(.stop 159 t30377 t30268)
(.stop 159 t30379 t30268)))))
(.left false 875000000000000000000000000
(.left true 267187500000000000000000000
(.right false 567187500000000000000000000
(.stop 255 t30238 t30265)
(.stop 191 t30238 t30266))
(.right false 567187500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t30371 t30265)
(.stop 159 t30373 t30265))
(.stop 255 t30235 t30266)))
(.left true 267187500000000000000000000
(.right false 567187500000000000000000000
(.stop 191 t30240 t30265)
(.stop 159 t30240 t30266))
(.right false 567187500000000000000000000
(.stop 255 t30239 t30265)
(.stop 191 t30239 t30266))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.left false 875000000000000000000000000
(.left true 66796875000000000000000000
(.stop 95 t30406 t30311)
(.stop 95 t30405 t30311))
(.left true 66796875000000000000000000
(.stop 95 t30408 t30311)
(.stop 95 t30407 t30311)))
(.left false 875000000000000000000000000
(.left true 66796875000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t30406 t30283)
(.stop 95 t30406 t30285))
(.stop 95 t30405 t30355))
(.left true 66796875000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t30408 t30283)
(.stop 95 t30408 t30285))
(.stop 95 t30407 t30355))))
(.left false 875000000000000000000000000
(.right false 721875000000000000000000000
(.left true 173671875000000000000000000
(.stop 95 t30398 t30311)
(.stop 127 t30397 t30311))
(.left true 173671875000000000000000000
(.stop 127 t30398 t30355)
(.stop 127 t30397 t30355)))
(.right false 721875000000000000000000000
(.left true 173671875000000000000000000
(.stop 95 t30400 t30311)
(.stop 127 t30399 t30311))
(.left true 173671875000000000000000000
(.stop 95 t30400 t30355)
(.stop 127 t30399 t30355)))))
(.left false 875000000000000000000000000
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.left true 244921875000000000000000000
(.stop 159 t30402 t30311)
(.stop 159 t30401 t30311))
(.left false 812500000000000000000000000
(.stop 159 t30371 t30311)
(.stop 159 t30373 t30311)))
(.left true 267187500000000000000000000
(.stop 191 t30238 t30355)
(.stop 159 t30235 t30355)))
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.left true 244921875000000000000000000
(.stop 127 t30404 t30311)
(.stop 159 t30403 t30311))
(.right false 670312500000000000000000000
(.stop 159 t30239 t30279)
(.stop 159 t30239 t30280)))
(.left true 267187500000000000000000000
(.stop 159 t30240 t30355)
(.stop 159 t30239 t30355)))))))))

theorem tree10_ok : Route.test 92 359 62353813137495 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1463750000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t30409 t30135)
(.left true 358671875000000000000000000
(.stop 63 t30410 t30135)
(.stop 63 t30411 t30135)))
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right false 309375000000000000000000000
(.stop 63 t30412 t30137)
(.stop 63 t30412 t30138))
(.right false 309375000000000000000000000
(.stop 47 t30413 t30137)
(.stop 63 t30413 t30138)))
(.left true 358671875000000000000000000
(.right false 309375000000000000000000000
(.stop 63 t30410 t30137)
(.right true 213750000000000000000000000
(.stop 63 t30410 t30140)
(.stop 95 t30410 t30139)))
(.right false 309375000000000000000000000
(.stop 63 t30411 t30137)
(.left true 450761718750000000000000000
(.stop 63 t30414 t30138)
(.stop 47 t30415 t30138))))))
(.left true 948046875000000000000000000
(.left false 125000000000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t30416 t30135)
(.stop 47 t30416 t30417))
(.right false 206250000000000000000000000
(.stop 47 t30418 t30135)
(.stop 47 t30418 t30417)))
(.stop 47 t30419 t30420)))
(.left true 579687500000000000000000000
(.left false 375000000000000000000000000
(.right false 206250000000000000000000000
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t30421 t30142)
(.stop 63 t30421 t30143))
(.left true 450761718750000000000000000
(.stop 63 t30422 t30135)
(.stop 47 t30423 t30135)))
(.left true 358671875000000000000000000
(.right false 309375000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t30424 t30137)
(.stop 95 t30425 t30137))
(.right true 213750000000000000000000000
(.stop 95 t30421 t30140)
(.left false 312500000000000000000000000
(.stop 95 t30424 t30139)
(.stop 95 t30425 t30139))))
(.right false 309375000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t30422 t30137)
(.stop 63 t30423 t30137))
(.left true 450761718750000000000000000
(.left false 312500000000000000000000000
(.stop 95 t30426 t30138)
(.stop 127 t30427 t30138))
(.stop 95 t30423 t30138)))))
(.right false 206250000000000000000000000
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t30428 t30142)
(.stop 127 t30428 t30143))
(.left true 450761718750000000000000000
(.right false 103125000000000000000000000
(.stop 63 t30429 t30142)
(.stop 95 t30429 t30143))
(.stop 63 t30430 t30135)))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t30428 t30149)
(.left false 437500000000000000000000000
(.stop 95 t30431 t30148)
(.stop 95 t30432 t30148)))
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 95 t30433 t30137)
(.stop 159 t30434 t30137))
(.stop 95 t30430 t30137)))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t30428 t30220)
(.stop 95 t30428 t30219))
(.left false 437500000000000000000000000
(.stop 127 t30431 t30139)
(.stop 127 t30432 t30139)))
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.stop 127 t30429 t30140)
(.left false 437500000000000000000000000
(.stop 95 t30433 t30139)
(.stop 95 t30434 t30139)))
(.left false 437500000000000000000000000
(.stop 63 t30435 t30138)
(.stop 95 t30436 t30138)))))))
(.left true 948046875000000000000000000
(.left false 375000000000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t30437 t30135)
(.left true 745449218750000000000000000
(.stop 47 t30438 t30417)
(.stop 47 t30439 t30417)))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.stop 47 t30440 t30135)
(.stop 47 t30441 t30135))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.stop 47 t30440 t30137)
(.stop 63 t30440 t30138))
(.stop 47 t30441 t30417))))
(.left false 375000000000000000000000000
(.stop 31 t30442 t30420)
(.stop 47 t30443 t30420)))))
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t30412 t30158)
(.stop 95 t30412 t30157))
(.right true 213750000000000000000000000
(.stop 63 t30412 t30160)
(.stop 95 t30412 t30159)))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t30444 t30445)
(.stop 47 t30446 t30445))
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.stop 63 t30444 t30160)
(.stop 63 t30444 t30159))
(.stop 63 t30446 t30447))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t30410 t30158)
(.left false 187500000000000000000000000
(.stop 95 t30448 t30157)
(.stop 95 t30449 t30157)))
(.right true 213750000000000000000000000
(.stop 95 t30410 t30160)
(.left false 187500000000000000000000000
(.stop 95 t30448 t30159)
(.stop 127 t30449 t30159))))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 187500000000000000000000000
(.stop 63 t30450 t30445)
(.stop 95 t30451 t30445))
(.stop 63 t30415 t30445))
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.stop 63 t30414 t30160)
(.left false 187500000000000000000000000
(.stop 63 t30450 t30159)
(.stop 95 t30451 t30159)))
(.left false 187500000000000000000000000
(.stop 63 t30452 t30447)
(.stop 63 t30453 t30447))))))
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t30412 t30183)
(.right false 721875000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t30454 t30180)
(.stop 95 t30455 t30180))
(.left false 62500000000000000000000000
(.stop 95 t30454 t30182)
(.stop 95 t30455 t30182))))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t30444 t30183)
(.stop 63 t30446 t30183))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t30444 t30180)
(.stop 63 t30446 t30180))
(.left true 450761718750000000000000000
(.left false 62500000000000000000000000
(.stop 63 t30456 t30182)
(.stop 95 t30457 t30182))
(.stop 63 t30446 t30182)))))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t30410 t30186)
(.stop 95 t30410 t30462))
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.stop 159 t30448 t30180)
(.right false 670312500000000000000000000
(.stop 95 t30449 t30189)
(.stop 127 t30449 t30190)))
(.left false 187500000000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t30448 t30458)
(.stop 95 t30448 t30459))
(.left false 218750000000000000000000000
(.stop 127 t30460 t30182)
(.stop 127 t30461 t30182)))))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 63 t30414 t30186)
(.stop 95 t30414 t30462))
(.stop 63 t30415 t30183))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t30450 t30180)
(.stop 95 t30451 t30180))
(.left false 187500000000000000000000000
(.stop 95 t30450 t30182)
(.left true 400112304687500000000000000
(.stop 95 t30463 t30182)
(.stop 95 t30464 t30182))))
(.right false 721875000000000000000000000
(.stop 95 t30415 t30180)
(.left false 187500000000000000000000000
(.stop 63 t30452 t30182)
(.stop 63 t30453 t30182))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t30416 t30465)
(.left true 745449218750000000000000000
(.stop 47 t30466 t30465)
(.stop 47 t30467 t30465)))
(.left false 125000000000000000000000000
(.left true 745449218750000000000000000
(.stop 63 t30468 t30469)
(.stop 47 t30470 t30469))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 47 t30466 t30471)
(.stop 63 t30466 t30472))
(.stop 47 t30467 t30469))))
(.right false 618750000000000000000000000
(.stop 47 t30419 t30465)
(.stop 47 t30419 t30469))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t30424 t30158)
(.stop 95 t30425 t30158))
(.left false 312500000000000000000000000
(.stop 95 t30424 t30160)
(.stop 95 t30425 t30160)))
(.right false 515625000000000000000000000
(.left false 312500000000000000000000000
(.stop 127 t30424 t30157)
(.stop 127 t30425 t30157))
(.left false 312500000000000000000000000
(.right false 567187500000000000000000000
(.stop 95 t30424 t30167)
(.stop 127 t30424 t30168))
(.right false 567187500000000000000000000
(.stop 127 t30425 t30167)
(.stop 127 t30425 t30168)))))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.right false 515625000000000000000000000
(.stop 95 t30422 t30158)
(.left false 312500000000000000000000000
(.stop 63 t30426 t30160)
(.stop 95 t30427 t30160)))
(.right false 515625000000000000000000000
(.stop 63 t30423 t30158)
(.stop 63 t30423 t30160)))
(.right false 515625000000000000000000000
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t30426 t30157)
(.stop 63 t30473 t30157))
(.left true 450761718750000000000000000
(.stop 95 t30427 t30157)
(.stop 63 t30474 t30157)))
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t30426 t30159)
(.stop 63 t30473 t30159))
(.left true 450761718750000000000000000
(.stop 127 t30427 t30159)
(.stop 95 t30474 t30159))))))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t30428 t30176)
(.stop 95 t30428 t30175))
(.right true 124687500000000000000000000
(.stop 95 t30428 t30178)
(.stop 95 t30428 t30177)))
(.right false 515625000000000000000000000
(.left false 437500000000000000000000000
(.right false 464062500000000000000000000
(.stop 95 t30431 t30169)
(.stop 127 t30431 t30170))
(.right false 464062500000000000000000000
(.stop 127 t30432 t30169)
(.stop 127 t30432 t30170)))
(.left false 437500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t30431 t30174)
(.stop 159 t30431 t30173))
(.right true 267187500000000000000000000
(.stop 127 t30432 t30174)
(.stop 159 t30432 t30173)))))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.right false 515625000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t30433 t30158)
(.stop 95 t30434 t30158))
(.right true 124687500000000000000000000
(.stop 63 t30429 t30178)
(.stop 95 t30429 t30177)))
(.right false 515625000000000000000000000
(.stop 95 t30430 t30158)
(.left false 437500000000000000000000000
(.stop 63 t30435 t30160)
(.stop 95 t30436 t30160))))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 127 t30433 t30157)
(.stop 127 t30434 t30157))
(.left false 437500000000000000000000000
(.stop 95 t30435 t30157)
(.stop 95 t30436 t30157)))
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.left true 400112304687500000000000000
(.stop 127 t30475 t30159)
(.stop 95 t30476 t30159))
(.right true 267187500000000000000000000
(.stop 95 t30434 t30174)
(.stop 127 t30434 t30173)))
(.left false 437500000000000000000000000
(.stop 95 t30435 t30159)
(.stop 95 t30436 t30159)))))))
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t30421 t30199)
(.right false 721875000000000000000000000
(.stop 95 t30421 t30197)
(.stop 95 t30421 t30187)))
(.left false 312500000000000000000000000
(.right false 721875000000000000000000000
(.right false 670312500000000000000000000
(.stop 127 t30424 t30189)
(.left false 281250000000000000000000000
(.stop 127 t30477 t30190)
(.stop 127 t30478 t30190)))
(.right true 267187500000000000000000000
(.stop 95 t30424 t30194)
(.left false 281250000000000000000000000
(.stop 127 t30477 t30193)
(.stop 127 t30478 t30193))))
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t30425 t30192)
(.stop 191 t30425 t30191))
(.right true 267187500000000000000000000
(.stop 127 t30425 t30194)
(.left true 303417968750000000000000000
(.stop 127 t30479 t30193)
(.stop 191 t30480 t30193))))))
(.right true 213750000000000000000000000
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 63 t30426 t30186)
(.stop 95 t30426 t30462))
(.stop 63 t30473 t30183))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 95 t30427 t30186)
(.stop 95 t30427 t30462))
(.stop 95 t30474 t30183)))
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left true 400112304687500000000000000
(.stop 95 t30481 t30180)
(.stop 95 t30482 t30180))
(.left true 400112304687500000000000000
(.stop 127 t30481 t30182)
(.stop 95 t30482 t30182)))
(.right false 721875000000000000000000000
(.stop 95 t30473 t30180)
(.stop 95 t30473 t30182)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left true 400112304687500000000000000
(.stop 127 t30483 t30180)
(.stop 95 t30484 t30180))
(.left true 400112304687500000000000000
(.right true 267187500000000000000000000
(.stop 95 t30483 t30194)
(.stop 127 t30483 t30193))
(.stop 127 t30484 t30182)))
(.right false 721875000000000000000000000
(.stop 95 t30474 t30180)
(.stop 95 t30474 t30182))))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t30428 t30199)
(.right false 721875000000000000000000000
(.stop 127 t30428 t30197)
(.stop 127 t30428 t30187)))
(.left true 450761718750000000000000000
(.right true 124687500000000000000000000
(.stop 95 t30429 t30199)
(.right false 721875000000000000000000000
(.stop 127 t30429 t30197)
(.stop 127 t30429 t30187)))
(.left false 437500000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t30435 t30186)
(.stop 95 t30435 t30462))
(.right false 721875000000000000000000000
(.stop 95 t30436 t30186)
(.stop 95 t30436 t30462)))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t30431 t30192)
(.left true 303417968750000000000000000
(.stop 127 t30485 t30191)
(.stop 159 t30486 t30191)))
(.right true 267187500000000000000000000
(.stop 127 t30432 t30192)
(.stop 191 t30432 t30191)))
(.left false 437500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t30431 t30194)
(.left true 303417968750000000000000000
(.stop 127 t30485 t30193)
(.stop 191 t30486 t30193)))
(.right true 267187500000000000000000000
(.stop 127 t30432 t30194)
(.left true 303417968750000000000000000
(.stop 127 t30487 t30193)
(.stop 159 t30488 t30193)))))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.left true 400112304687500000000000000
(.stop 159 t30475 t30180)
(.stop 127 t30476 t30180))
(.right true 267187500000000000000000000
(.stop 127 t30434 t30192)
(.stop 159 t30434 t30191)))
(.left false 437500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t30433 t30194)
(.left true 400112304687500000000000000
(.stop 127 t30475 t30193)
(.stop 127 t30476 t30193)))
(.right true 267187500000000000000000000
(.stop 127 t30434 t30194)
(.stop 191 t30434 t30193))))
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t30435 t30180)
(.stop 127 t30436 t30180))
(.left false 437500000000000000000000000
(.stop 127 t30435 t30182)
(.left true 510620117187500000000000000
(.stop 95 t30489 t30182)
(.stop 95 t30490 t30182)))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 47 t30438 t30445)
(.stop 63 t30438 t30447))
(.stop 47 t30439 t30465))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 63 t30440 t30445)
(.left false 437500000000000000000000000
(.stop 63 t30491 t30447)
(.stop 63 t30492 t30447)))
(.stop 47 t30441 t30465)))
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.left false 312500000000000000000000000
(.stop 95 t30493 t30469)
(.right false 721875000000000000000000000
(.stop 63 t30494 t30471)
(.stop 63 t30494 t30472)))
(.stop 47 t30439 t30469))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t30491 t30183)
(.stop 63 t30492 t30183))
(.left false 437500000000000000000000000
(.stop 95 t30491 t30495)
(.stop 95 t30492 t30495)))
(.stop 47 t30441 t30469))))
(.left false 375000000000000000000000000
(.right false 618750000000000000000000000
(.stop 31 t30442 t30465)
(.stop 31 t30442 t30469))
(.right false 618750000000000000000000000
(.stop 47 t30443 t30465)
(.stop 47 t30443 t30469)))))))
(.left true 2937187500000000000000000000
(.left false 250000000000000000000000000
(.right false 412500000000000000000000000
(.left true 2126796875000000000000000000
(.stop 23 t30496 t30420)
(.stop 23 t30497 t30420))
(.left true 2126796875000000000000000000
(.stop 31 t30496 t30498)
(.stop 23 t30497 t30498)))
(.right false 412500000000000000000000000
(.left true 2126796875000000000000000000
(.stop 31 t30499 t30420)
(.stop 23 t30500 t30420))
(.left true 2126796875000000000000000000
(.stop 95 t30499 t30498)
(.stop 23 t30500 t30498))))
(.left false 250000000000000000000000000
(.left true 3894921875000000000000000000
(.stop 23 t30501 t30502)
(.stop 15 t30503 t30502))
(.left true 3894921875000000000000000000
(.stop 23 t30504 t30502)
(.stop 23 t30505 t30502)))))
(.left false 750000000000000000000000000
(.left true 1463750000000000000000000000
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 625000000000000000000000000
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.stop 95 t30506 t30142)
(.left false 562500000000000000000000000
(.stop 95 t30507 t30143)
(.right false 154687500000000000000000000
(.stop 95 t30508 t30202)
(.stop 95 t30508 t30203))))
(.right false 103125000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t30509 t30142)
(.stop 63 t30510 t30142))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 95 t30511 t30143)
(.stop 95 t30512 t30143))
(.stop 95 t30510 t30143))))
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.stop 95 t30513 t30142)
(.right true 213750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t30514 t30208)
(.stop 95 t30515 t30208))
(.right false 154687500000000000000000000
(.stop 95 t30513 t30206)
(.stop 127 t30513 t30207))))
(.right false 103125000000000000000000000
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.stop 63 t30516 t30142)
(.stop 95 t30517 t30142))
(.left false 687500000000000000000000000
(.stop 63 t30518 t30142)
(.stop 63 t30519 t30142)))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.right false 154687500000000000000000000
(.stop 95 t30516 t30202)
(.stop 95 t30516 t30203))
(.right false 154687500000000000000000000
(.stop 95 t30517 t30202)
(.stop 95 t30517 t30203)))
(.left false 687500000000000000000000000
(.stop 95 t30518 t30143)
(.stop 95 t30519 t30143))))))
(.left false 625000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t30507 t30149)
(.stop 95 t30508 t30149))
(.right false 257812500000000000000000000
(.stop 127 t30506 t30153)
(.left false 562500000000000000000000000
(.stop 95 t30507 t30154)
(.stop 95 t30508 t30154))))
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t30511 t30149)
(.stop 95 t30512 t30149))
(.left false 562500000000000000000000000
(.stop 95 t30511 t30148)
(.stop 127 t30512 t30148)))
(.left false 562500000000000000000000000
(.stop 95 t30520 t30137)
(.stop 127 t30521 t30137))))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t30506 t30220)
(.stop 95 t30506 t30219))
(.left false 562500000000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t30507 t30216)
(.stop 127 t30507 t30218))
(.right false 360937500000000000000000000
(.stop 127 t30508 t30216)
(.stop 127 t30508 t30218))))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 95 t30511 t30140)
(.stop 95 t30512 t30140))
(.left false 562500000000000000000000000
(.stop 63 t30520 t30140)
(.stop 95 t30521 t30140)))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 127 t30511 t30139)
(.stop 159 t30512 t30139))
(.left false 562500000000000000000000000
(.stop 95 t30520 t30139)
(.stop 95 t30521 t30139))))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t30513 t30212)
(.stop 191 t30513 t30211))
(.right false 257812500000000000000000000
(.stop 159 t30513 t30153)
(.left false 687500000000000000000000000
(.stop 95 t30514 t30154)
(.stop 95 t30515 t30154))))
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t30516 t30149)
(.stop 127 t30517 t30149))
(.left false 687500000000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t30516 t30153)
(.stop 95 t30516 t30154))
(.right false 257812500000000000000000000
(.stop 95 t30517 t30153)
(.stop 95 t30517 t30154))))
(.right true 213750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t30518 t30149)
(.stop 95 t30519 t30149))
(.left false 687500000000000000000000000
(.stop 95 t30518 t30148)
(.stop 95 t30519 t30148)))))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t30513 t30220)
(.stop 127 t30513 t30219))
(.right false 360937500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t30514 t30216)
(.stop 127 t30515 t30216))
(.left false 687500000000000000000000000
(.stop 127 t30514 t30218)
(.stop 127 t30515 t30218))))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.right true 124687500000000000000000000
(.stop 95 t30522 t30220)
(.left false 687500000000000000000000000
(.stop 95 t30516 t30219)
(.stop 95 t30517 t30219)))
(.left false 687500000000000000000000000
(.stop 95 t30518 t30140)
(.stop 127 t30519 t30140)))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t30516 t30216)
(.stop 127 t30516 t30218))
(.right false 360937500000000000000000000
(.stop 127 t30517 t30216)
(.stop 127 t30517 t30218)))
(.left false 687500000000000000000000000
(.stop 95 t30518 t30139)
(.stop 127 t30519 t30139))))))))
(.left true 948046875000000000000000000
(.left false 625000000000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.stop 63 t30523 t30135)
(.stop 47 t30524 t30135))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.stop 63 t30523 t30137)
(.stop 95 t30523 t30138))
(.stop 47 t30524 t30417)))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.stop 63 t30525 t30142)
(.stop 95 t30525 t30143))
(.stop 47 t30526 t30135))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t30527 t30137)
(.stop 63 t30528 t30137))
(.right true 213750000000000000000000000
(.stop 95 t30525 t30140)
(.stop 95 t30525 t30139)))
(.stop 63 t30526 t30417))))
(.left false 625000000000000000000000000
(.stop 47 t30529 t30420)
(.left true 1187480468750000000000000000
(.stop 47 t30530 t30420)
(.stop 31 t30531 t30420)))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t30506 t30176)
(.stop 95 t30506 t30178))
(.right false 515625000000000000000000000
(.stop 127 t30506 t30175)
(.stop 127 t30506 t30177)))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.right true 124687500000000000000000000
(.stop 95 t30509 t30176)
(.stop 127 t30509 t30175))
(.left false 562500000000000000000000000
(.stop 95 t30520 t30158)
(.stop 95 t30521 t30158)))
(.left true 450761718750000000000000000
(.right true 124687500000000000000000000
(.stop 95 t30509 t30178)
(.stop 127 t30509 t30177))
(.left false 562500000000000000000000000
(.stop 95 t30520 t30160)
(.stop 95 t30521 t30160)))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.left false 562500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t30507 t30242)
(.stop 159 t30507 t30241))
(.right true 267187500000000000000000000
(.stop 127 t30508 t30242)
(.stop 159 t30508 t30241)))
(.left false 562500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t30507 t30174)
(.stop 159 t30507 t30173))
(.right true 267187500000000000000000000
(.stop 127 t30508 t30174)
(.stop 159 t30508 t30173))))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 159 t30511 t30157)
(.right false 464062500000000000000000000
(.stop 127 t30512 t30169)
(.stop 127 t30512 t30170)))
(.left false 562500000000000000000000000
(.stop 95 t30520 t30157)
(.stop 95 t30521 t30157)))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t30511 t30174)
(.stop 127 t30511 t30173))
(.right true 267187500000000000000000000
(.stop 127 t30512 t30174)
(.stop 127 t30512 t30173)))
(.left false 562500000000000000000000000
(.stop 95 t30520 t30159)
(.stop 127 t30521 t30159))))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t30513 t30176)
(.stop 95 t30513 t30178))
(.right false 515625000000000000000000000
(.stop 127 t30513 t30175)
(.stop 127 t30513 t30177)))
(.right true 124687500000000000000000000
(.left true 450761718750000000000000000
(.right false 515625000000000000000000000
(.stop 95 t30522 t30176)
(.stop 95 t30522 t30178))
(.left false 687500000000000000000000000
(.stop 95 t30518 t30251)
(.stop 95 t30519 t30251)))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 127 t30522 t30175)
(.left false 687500000000000000000000000
(.stop 95 t30518 t30175)
(.stop 95 t30519 t30175)))
(.left true 450761718750000000000000000
(.stop 127 t30522 t30177)
(.stop 127 t30532 t30177)))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.right true 267187500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t30514 t30242)
(.stop 127 t30515 t30242))
(.left false 687500000000000000000000000
(.stop 159 t30514 t30241)
(.stop 159 t30515 t30241)))
(.right true 267187500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t30514 t30174)
(.stop 127 t30515 t30174))
(.left false 687500000000000000000000000
(.stop 159 t30514 t30173)
(.stop 159 t30515 t30173))))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t30516 t30242)
(.stop 159 t30516 t30241))
(.right true 267187500000000000000000000
(.stop 127 t30517 t30242)
(.stop 159 t30517 t30241)))
(.left false 687500000000000000000000000
(.stop 127 t30518 t30157)
(.stop 127 t30519 t30157)))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t30516 t30174)
(.stop 127 t30517 t30174))
(.left false 687500000000000000000000000
(.stop 127 t30516 t30173)
(.stop 127 t30517 t30173)))
(.left false 687500000000000000000000000
(.stop 127 t30518 t30159)
(.stop 127 t30519 t30159)))))))
(.left false 625000000000000000000000000
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 127 t30506 t30199)
(.right false 721875000000000000000000000
(.stop 127 t30506 t30197)
(.stop 127 t30506 t30187)))
(.right true 124687500000000000000000000
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 95 t30511 t30199)
(.stop 95 t30512 t30199))
(.stop 95 t30510 t30199))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 127 t30509 t30197)
(.stop 127 t30509 t30187))
(.right false 721875000000000000000000000
(.stop 127 t30510 t30197)
(.stop 127 t30510 t30187)))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t30507 t30192)
(.stop 127 t30508 t30192))
(.left false 562500000000000000000000000
(.stop 159 t30507 t30191)
(.stop 159 t30508 t30191)))
(.right true 267187500000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t30507 t30194)
(.stop 127 t30508 t30194))
(.left false 562500000000000000000000000
(.stop 159 t30507 t30193)
(.stop 159 t30508 t30193))))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t30511 t30192)
(.stop 159 t30511 t30191))
(.right true 267187500000000000000000000
(.stop 127 t30512 t30192)
(.stop 127 t30512 t30191)))
(.left false 562500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t30511 t30194)
(.stop 159 t30511 t30193))
(.right true 267187500000000000000000000
(.stop 127 t30512 t30194)
(.stop 127 t30512 t30193))))
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t30520 t30180)
(.left true 510620117187500000000000000
(.stop 95 t30533 t30180)
(.stop 95 t30534 t30180)))
(.left false 562500000000000000000000000
(.left true 510620117187500000000000000
(.stop 127 t30535 t30182)
(.stop 95 t30536 t30182))
(.left true 510620117187500000000000000
(.stop 127 t30533 t30182)
(.stop 95 t30534 t30182)))))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t30513 t30253)
(.stop 95 t30513 t30188))
(.right false 721875000000000000000000000
(.stop 127 t30513 t30197)
(.stop 127 t30513 t30187)))
(.right true 124687500000000000000000000
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.stop 95 t30516 t30199)
(.stop 95 t30517 t30199))
(.left false 687500000000000000000000000
(.stop 95 t30518 t30199)
(.stop 95 t30519 t30199)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 127 t30522 t30197)
(.stop 127 t30522 t30187))
(.right false 721875000000000000000000000
(.stop 127 t30532 t30197)
(.stop 127 t30532 t30187)))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 255 t30513 t30192)
(.left false 687500000000000000000000000
(.stop 159 t30514 t30191)
(.stop 127 t30515 t30191)))
(.right true 267187500000000000000000000
(.stop 191 t30513 t30194)
(.left false 687500000000000000000000000
(.stop 159 t30514 t30193)
(.stop 127 t30515 t30193))))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t30516 t30192)
(.stop 127 t30517 t30192))
(.left false 687500000000000000000000000
(.stop 127 t30516 t30191)
(.stop 127 t30517 t30191)))
(.right true 267187500000000000000000000
(.stop 319 t30522 t30194)
(.left false 687500000000000000000000000
(.stop 127 t30516 t30193)
(.stop 127 t30517 t30193))))
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t30518 t30192)
(.stop 127 t30518 t30191))
(.right true 267187500000000000000000000
(.stop 127 t30519 t30192)
(.stop 127 t30519 t30191)))
(.left false 687500000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t30518 t30194)
(.stop 127 t30518 t30193))
(.right true 267187500000000000000000000
(.stop 127 t30519 t30194)
(.stop 127 t30519 t30193)))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t30523 t30158)
(.stop 95 t30523 t30160))
(.right false 515625000000000000000000000
(.stop 95 t30523 t30157)
(.stop 95 t30523 t30159)))
(.stop 63 t30524 t30465))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t30525 t30158)
(.stop 127 t30525 t30160))
(.right false 515625000000000000000000000
(.stop 95 t30525 t30157)
(.stop 127 t30525 t30159)))
(.right true 213750000000000000000000000
(.stop 63 t30526 t30538)
(.stop 63 t30526 t30537))))
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t30539 t30183)
(.stop 95 t30540 t30183))
(.right false 721875000000000000000000000
(.stop 95 t30523 t30180)
(.left false 562500000000000000000000000
(.stop 63 t30539 t30182)
(.stop 95 t30540 t30182))))
(.stop 63 t30524 t30469))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t30525 t30199)
(.left false 687500000000000000000000000
(.stop 95 t30527 t30198)
(.stop 95 t30528 t30198)))
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t30527 t30180)
(.stop 95 t30528 t30180))
(.left false 687500000000000000000000000
(.stop 95 t30527 t30182)
(.stop 95 t30528 t30182))))
(.right true 213750000000000000000000000
(.stop 63 t30526 t30183)
(.stop 63 t30526 t30495)))))
(.left false 625000000000000000000000000
(.right false 618750000000000000000000000
(.stop 47 t30529 t30465)
(.stop 47 t30529 t30469))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t30530 t30465)
(.stop 31 t30531 t30465))
(.left true 1187480468750000000000000000
(.stop 47 t30530 t30469)
(.stop 31 t30531 t30469)))))))
(.left true 2937187500000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t30541 t30420)
(.stop 23 t30542 t30420))
(.left false 625000000000000000000000000
(.stop 31 t30541 t30498)
(.stop 31 t30542 t30498)))
(.right false 412500000000000000000000000
(.stop 31 t30543 t30420)
(.left false 625000000000000000000000000
(.stop 23 t30544 t30498)
(.stop 23 t30545 t30498))))
(.left true 3894921875000000000000000000
(.left false 625000000000000000000000000
(.stop 15 t30546 t30502)
(.stop 23 t30547 t30502))
(.left false 625000000000000000000000000
(.stop 15 t30548 t30502)
(.stop 15 t30549 t30502)))))
(.left true 1463750000000000000000000000
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t30550 t30142)
(.stop 95 t30551 t30142))
(.right true 213750000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t30550 t30208)
(.stop 95 t30551 t30208))
(.right false 154687500000000000000000000
(.stop 127 t30552 t30206)
(.stop 159 t30552 t30207))))
(.right false 103125000000000000000000000
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.stop 95 t30553 t30142)
(.stop 95 t30554 t30142))
(.left false 812500000000000000000000000
(.stop 95 t30555 t30142)
(.stop 95 t30556 t30142)))
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.right false 154687500000000000000000000
(.stop 95 t30553 t30202)
(.stop 127 t30553 t30203))
(.right true 213750000000000000000000000
(.stop 95 t30554 t30208)
(.right false 154687500000000000000000000
(.stop 95 t30554 t30206)
(.stop 95 t30554 t30207))))
(.left false 812500000000000000000000000
(.right false 154687500000000000000000000
(.stop 95 t30555 t30202)
(.stop 95 t30555 t30203))
(.right false 154687500000000000000000000
(.stop 95 t30556 t30202)
(.stop 95 t30556 t30203))))))
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t30557 t30142)
(.stop 95 t30558 t30142))
(.right true 213750000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t30557 t30208)
(.stop 95 t30558 t30208))
(.right false 154687500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t30557 t30206)
(.stop 95 t30558 t30206))
(.left false 937500000000000000000000000
(.stop 95 t30557 t30207)
(.stop 95 t30558 t30207)))))
(.right false 103125000000000000000000000
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.stop 95 t30559 t30142)
(.stop 95 t30560 t30142))
(.left false 937500000000000000000000000
(.stop 95 t30561 t30142)
(.stop 127 t30562 t30142)))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t30559 t30208)
(.right false 154687500000000000000000000
(.stop 95 t30559 t30206)
(.stop 95 t30559 t30207)))
(.right true 213750000000000000000000000
(.stop 127 t30560 t30208)
(.right false 154687500000000000000000000
(.stop 95 t30560 t30206)
(.stop 95 t30560 t30207))))
(.left false 937500000000000000000000000
(.right false 154687500000000000000000000
(.stop 95 t30561 t30202)
(.right true 213750000000000000000000000
(.stop 95 t30561 t30563)
(.stop 95 t30561 t30207)))
(.right true 213750000000000000000000000
(.left true 510620117187500000000000000
(.stop 95 t30564 t30208)
(.stop 95 t30565 t30208))
(.right false 154687500000000000000000000
(.stop 95 t30562 t30206)
(.stop 95 t30562 t30207))))))))
(.left false 875000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t30552 t30212)
(.left false 812500000000000000000000000
(.stop 95 t30550 t30211)
(.stop 95 t30551 t30211)))
(.right false 257812500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t30550 t30153)
(.stop 95 t30551 t30153))
(.left false 812500000000000000000000000
(.stop 127 t30550 t30154)
(.stop 127 t30551 t30154))))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t30553 t30212)
(.stop 95 t30553 t30211))
(.right true 124687500000000000000000000
(.stop 95 t30554 t30212)
(.stop 95 t30554 t30211)))
(.left false 812500000000000000000000000
(.stop 127 t30555 t30149)
(.right true 124687500000000000000000000
(.stop 95 t30556 t30212)
(.stop 95 t30556 t30211))))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t30553 t30153)
(.stop 95 t30554 t30153))
(.left false 812500000000000000000000000
(.stop 95 t30553 t30154)
(.stop 127 t30554 t30154)))
(.left false 812500000000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t30555 t30153)
(.stop 95 t30555 t30154))
(.right false 257812500000000000000000000
(.stop 95 t30556 t30153)
(.stop 95 t30556 t30154))))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t30552 t30220)
(.left false 812500000000000000000000000
(.stop 95 t30550 t30219)
(.stop 95 t30551 t30219)))
(.left true 450761718750000000000000000
(.right true 124687500000000000000000000
(.stop 127 t30566 t30220)
(.left false 812500000000000000000000000
(.stop 95 t30553 t30219)
(.stop 95 t30554 t30219)))
(.left false 812500000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t30555 t30220)
(.stop 95 t30555 t30219))
(.right true 124687500000000000000000000
(.stop 95 t30556 t30220)
(.stop 95 t30556 t30219)))))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t30550 t30216)
(.stop 127 t30551 t30216))
(.left false 812500000000000000000000000
(.stop 127 t30550 t30218)
(.stop 127 t30551 t30218)))
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.right false 360937500000000000000000000
(.stop 127 t30553 t30216)
(.stop 127 t30553 t30218))
(.right false 360937500000000000000000000
(.stop 127 t30554 t30216)
(.stop 127 t30554 t30218)))
(.left false 812500000000000000000000000
(.stop 159 t30555 t30139)
(.right false 360937500000000000000000000
(.stop 95 t30556 t30216)
(.stop 95 t30556 t30218)))))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 127 t30567 t30212)
(.left false 937500000000000000000000000
(.stop 95 t30557 t30211)
(.stop 95 t30558 t30211)))
(.right false 257812500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t30557 t30153)
(.stop 95 t30558 t30153))
(.left false 937500000000000000000000000
(.stop 127 t30557 t30154)
(.stop 127 t30558 t30154))))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t30559 t30212)
(.stop 95 t30559 t30211))
(.right true 124687500000000000000000000
(.stop 95 t30560 t30212)
(.stop 95 t30560 t30211)))
(.left false 937500000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t30561 t30212)
(.stop 95 t30561 t30211))
(.right true 124687500000000000000000000
(.stop 95 t30562 t30212)
(.stop 127 t30562 t30211))))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t30559 t30153)
(.stop 95 t30560 t30153))
(.left false 937500000000000000000000000
(.stop 127 t30559 t30154)
(.stop 127 t30560 t30154)))
(.left false 937500000000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t30561 t30153)
(.stop 95 t30561 t30154))
(.right false 257812500000000000000000000
(.stop 95 t30562 t30153)
(.stop 95 t30562 t30154))))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 127 t30567 t30220)
(.left false 937500000000000000000000000
(.stop 95 t30557 t30219)
(.stop 95 t30558 t30219)))
(.left true 450761718750000000000000000
(.right true 124687500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t30559 t30220)
(.stop 95 t30560 t30220))
(.left false 937500000000000000000000000
(.stop 95 t30559 t30219)
(.stop 95 t30560 t30219)))
(.left false 937500000000000000000000000
(.right true 124687500000000000000000000
(.stop 95 t30561 t30220)
(.stop 95 t30561 t30219))
(.right true 124687500000000000000000000
(.stop 95 t30562 t30220)
(.stop 95 t30562 t30219)))))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t30557 t30216)
(.stop 127 t30558 t30216))
(.left false 937500000000000000000000000
(.stop 127 t30557 t30218)
(.stop 127 t30558 t30218)))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.right false 360937500000000000000000000
(.stop 127 t30559 t30216)
(.stop 127 t30559 t30218))
(.right false 360937500000000000000000000
(.stop 127 t30560 t30216)
(.stop 127 t30560 t30218)))
(.left false 937500000000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t30561 t30216)
(.stop 95 t30561 t30218))
(.right false 360937500000000000000000000
(.stop 95 t30562 t30216)
(.stop 95 t30562 t30218)))))))))
(.left false 875000000000000000000000000
(.left true 948046875000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t30568 t30142)
(.stop 63 t30569 t30142))
(.left false 812500000000000000000000000
(.stop 63 t30568 t30143)
(.stop 63 t30569 t30143)))
(.stop 63 t30570 t30135))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t30568 t30137)
(.stop 127 t30569 t30137))
(.right true 213750000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t30568 t30140)
(.stop 95 t30569 t30140))
(.left false 812500000000000000000000000
(.stop 95 t30568 t30139)
(.stop 95 t30569 t30139))))
(.right false 309375000000000000000000000
(.stop 63 t30570 t30137)
(.stop 95 t30570 t30138))))
(.left true 1187480468750000000000000000
(.right false 206250000000000000000000000
(.stop 47 t30571 t30135)
(.stop 47 t30571 t30417))
(.stop 31 t30572 t30420)))
(.left true 948046875000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.left false 937500000000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t30573 t30142)
(.stop 95 t30573 t30143))
(.right false 103125000000000000000000000
(.stop 95 t30574 t30142)
(.stop 127 t30574 t30143)))
(.left false 937500000000000000000000000
(.stop 63 t30575 t30135)
(.stop 63 t30576 t30135)))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.left false 937500000000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t30573 t30149)
(.stop 95 t30573 t30148))
(.right true 213750000000000000000000000
(.stop 127 t30574 t30149)
(.stop 95 t30574 t30148)))
(.left false 937500000000000000000000000
(.stop 63 t30575 t30137)
(.stop 63 t30576 t30137)))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t30573 t30140)
(.right true 124687500000000000000000000
(.stop 95 t30574 t30220)
(.stop 95 t30574 t30219)))
(.left false 937500000000000000000000000
(.stop 95 t30573 t30139)
(.stop 95 t30574 t30139)))
(.left false 937500000000000000000000000
(.stop 63 t30575 t30138)
(.stop 95 t30576 t30138)))))
(.left true 1187480468750000000000000000
(.right false 206250000000000000000000000
(.stop 47 t30577 t30135)
(.stop 95 t30577 t30417))
(.stop 47 t30578 t30420)))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t30552 t30176)
(.stop 127 t30552 t30178))
(.right false 515625000000000000000000000
(.stop 127 t30552 t30175)
(.stop 127 t30552 t30177)))
(.right true 124687500000000000000000000
(.left true 450761718750000000000000000
(.right false 515625000000000000000000000
(.stop 127 t30566 t30176)
(.left false 812500000000000000000000000
(.stop 95 t30553 t30178)
(.stop 95 t30554 t30178)))
(.left false 812500000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t30555 t30176)
(.stop 95 t30555 t30178))
(.right false 515625000000000000000000000
(.stop 95 t30556 t30176)
(.stop 95 t30556 t30178))))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 159 t30566 t30175)
(.left false 812500000000000000000000000
(.stop 95 t30555 t30175)
(.stop 95 t30556 t30175)))
(.left true 450761718750000000000000000
(.stop 127 t30566 t30177)
(.left false 812500000000000000000000000
(.stop 95 t30555 t30177)
(.stop 95 t30556 t30177))))))
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t30550 t30242)
(.stop 127 t30551 t30242))
(.right false 464062500000000000000000000
(.stop 159 t30552 t30248)
(.stop 159 t30552 t30249)))
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t30553 t30242)
(.stop 127 t30553 t30241))
(.right true 267187500000000000000000000
(.stop 127 t30554 t30242)
(.stop 127 t30554 t30241)))
(.left false 812500000000000000000000000
(.stop 127 t30555 t30157)
(.right true 267187500000000000000000000
(.stop 127 t30556 t30242)
(.stop 127 t30556 t30241)))))
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 191 t30552 t30174)
(.stop 191 t30552 t30173))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.stop 191 t30566 t30174)
(.stop 255 t30566 t30173))
(.left false 812500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t30555 t30174)
(.stop 127 t30555 t30173))
(.right true 267187500000000000000000000
(.stop 127 t30556 t30174)
(.stop 127 t30556 t30173)))))))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t30557 t30176)
(.stop 95 t30558 t30176))
(.left false 937500000000000000000000000
(.stop 95 t30557 t30178)
(.stop 95 t30558 t30178)))
(.left true 450761718750000000000000000
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t30559 t30176)
(.stop 95 t30560 t30176))
(.left false 937500000000000000000000000
(.stop 95 t30559 t30178)
(.stop 95 t30560 t30178)))
(.left false 937500000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t30561 t30176)
(.stop 95 t30561 t30178))
(.right false 515625000000000000000000000
(.stop 95 t30562 t30176)
(.stop 127 t30562 t30178)))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 127 t30567 t30175)
(.stop 127 t30567 t30177))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.stop 95 t30559 t30175)
(.stop 95 t30560 t30175))
(.left false 937500000000000000000000000
(.stop 95 t30561 t30175)
(.stop 95 t30562 t30175)))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.stop 95 t30559 t30177)
(.stop 95 t30560 t30177))
(.left false 937500000000000000000000000
(.stop 95 t30561 t30177)
(.stop 95 t30562 t30177))))))
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 255 t30567 t30242)
(.right false 464062500000000000000000000
(.stop 127 t30567 t30248)
(.stop 127 t30567 t30249)))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t30559 t30242)
(.stop 127 t30560 t30242))
(.left false 937500000000000000000000000
(.stop 127 t30559 t30241)
(.stop 127 t30560 t30241)))
(.left false 937500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t30561 t30242)
(.stop 127 t30561 t30241))
(.right true 267187500000000000000000000
(.stop 127 t30562 t30242)
(.stop 127 t30562 t30241)))))
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 159 t30567 t30174)
(.stop 159 t30567 t30173))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.stop 191 t30579 t30174)
(.stop 159 t30579 t30173))
(.left false 937500000000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t30561 t30174)
(.stop 127 t30561 t30173))
(.right true 267187500000000000000000000
(.stop 127 t30562 t30174)
(.stop 127 t30562 t30173))))))))
(.right true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right true 124687500000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.stop 127 t30552 t30253)
(.stop 127 t30552 t30188))
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.stop 127 t30553 t30199)
(.right false 721875000000000000000000000
(.stop 95 t30554 t30253)
(.stop 95 t30554 t30188)))
(.left false 812500000000000000000000000
(.stop 127 t30555 t30199)
(.right false 721875000000000000000000000
(.stop 95 t30556 t30253)
(.stop 95 t30556 t30188)))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.stop 127 t30552 t30197)
(.stop 127 t30552 t30187))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 127 t30566 t30197)
(.stop 127 t30566 t30187))
(.right false 721875000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t30555 t30197)
(.stop 95 t30556 t30197))
(.stop 159 t30581 t30187)))))
(.right true 124687500000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t30557 t30253)
(.stop 95 t30558 t30253))
(.left false 937500000000000000000000000
(.stop 95 t30557 t30188)
(.stop 95 t30558 t30188)))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t30559 t30253)
(.stop 95 t30559 t30188))
(.right false 721875000000000000000000000
(.stop 95 t30560 t30253)
(.stop 127 t30560 t30188)))
(.left false 937500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t30561 t30253)
(.stop 95 t30561 t30188))
(.right false 721875000000000000000000000
(.stop 127 t30562 t30253)
(.right true 66796875000000000000000000
(.stop 95 t30562 t30583)
(.stop 95 t30562 t30582))))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.stop 127 t30567 t30197)
(.stop 127 t30567 t30187))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 159 t30579 t30197)
(.stop 127 t30579 t30187))
(.right false 721875000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t30561 t30197)
(.stop 95 t30562 t30197))
(.left false 937500000000000000000000000
(.stop 95 t30561 t30187)
(.stop 95 t30562 t30187)))))))
(.left false 875000000000000000000000000
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.right false 721875000000000000000000000
(.stop 159 t30552 t30192)
(.stop 159 t30552 t30194))
(.right false 721875000000000000000000000
(.stop 159 t30552 t30191)
(.stop 159 t30552 t30193)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 191 t30566 t30192)
(.stop 191 t30566 t30191))
(.right true 267187500000000000000000000
(.stop 159 t30566 t30194)
(.stop 191 t30566 t30193)))
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t30555 t30192)
(.stop 127 t30556 t30192))
(.left false 812500000000000000000000000
(.stop 127 t30555 t30191)
(.stop 127 t30556 t30191)))
(.right true 267187500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t30555 t30194)
(.stop 127 t30556 t30194))
(.left false 812500000000000000000000000
(.stop 127 t30555 t30193)
(.stop 127 t30556 t30193))))))
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.right false 721875000000000000000000000
(.stop 127 t30567 t30192)
(.stop 127 t30567 t30194))
(.right false 721875000000000000000000000
(.stop 127 t30567 t30191)
(.stop 127 t30567 t30193)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 159 t30579 t30192)
(.stop 159 t30579 t30191))
(.right true 267187500000000000000000000
(.stop 159 t30579 t30194)
(.stop 127 t30579 t30193)))
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 255 t30580 t30192)
(.stop 159 t30580 t30191))
(.right true 267187500000000000000000000
(.stop 159 t30580 t30194)
(.stop 127 t30580 t30193))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 875000000000000000000000000
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t30568 t30158)
(.stop 95 t30569 t30158))
(.left false 812500000000000000000000000
(.stop 95 t30568 t30160)
(.stop 159 t30569 t30160)))
(.right false 515625000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t30568 t30157)
(.stop 95 t30569 t30157))
(.left false 812500000000000000000000000
(.stop 95 t30568 t30159)
(.stop 95 t30569 t30159))))
(.right true 213750000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t30584 t30538)
(.stop 63 t30585 t30538))
(.right false 515625000000000000000000000
(.stop 63 t30570 t30157)
(.stop 63 t30570 t30159))))
(.right true 213750000000000000000000000
(.left true 745449218750000000000000000
(.right true 124687500000000000000000000
(.left false 937500000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t30573 t30176)
(.stop 95 t30573 t30178))
(.right false 515625000000000000000000000
(.stop 95 t30574 t30176)
(.stop 95 t30574 t30178)))
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t30573 t30175)
(.stop 95 t30574 t30175))
(.left false 937500000000000000000000000
(.stop 95 t30573 t30177)
(.stop 95 t30574 t30177))))
(.left false 937500000000000000000000000
(.stop 95 t30575 t30538)
(.right false 515625000000000000000000000
(.stop 63 t30576 t30158)
(.stop 95 t30576 t30160))))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t30573 t30157)
(.stop 95 t30574 t30157))
(.left false 937500000000000000000000000
(.stop 95 t30573 t30159)
(.stop 95 t30574 t30159)))
(.right false 515625000000000000000000000
(.stop 95 t30586 t30157)
(.stop 95 t30586 t30159)))))
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.left true 745449218750000000000000000
(.right true 124687500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t30568 t30199)
(.stop 95 t30569 t30199))
(.left false 812500000000000000000000000
(.stop 95 t30568 t30198)
(.stop 127 t30569 t30198)))
(.left false 812500000000000000000000000
(.stop 63 t30584 t30183)
(.stop 95 t30585 t30183)))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t30568 t30180)
(.stop 95 t30569 t30180))
(.left false 812500000000000000000000000
(.stop 95 t30568 t30182)
(.stop 95 t30569 t30182)))
(.left false 812500000000000000000000000
(.stop 63 t30584 t30495)
(.stop 63 t30585 t30495))))
(.right true 213750000000000000000000000
(.left true 745449218750000000000000000
(.right true 124687500000000000000000000
(.left false 937500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t30573 t30253)
(.stop 95 t30573 t30188))
(.right false 721875000000000000000000000
(.stop 95 t30574 t30253)
(.stop 95 t30574 t30188)))
(.left false 937500000000000000000000000
(.stop 127 t30573 t30198)
(.stop 159 t30574 t30198)))
(.left false 937500000000000000000000000
(.stop 127 t30575 t30183)
(.right true 124687500000000000000000000
(.stop 63 t30576 t30199)
(.stop 95 t30576 t30198))))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t30573 t30180)
(.stop 95 t30574 t30180))
(.left false 937500000000000000000000000
(.stop 95 t30573 t30182)
(.stop 95 t30574 t30182)))
(.left false 937500000000000000000000000
(.stop 95 t30575 t30495)
(.stop 95 t30576 t30495))))))
(.left false 875000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t30571 t30465)
(.stop 31 t30572 t30465))
(.left true 1187480468750000000000000000
(.stop 63 t30571 t30469)
(.stop 31 t30572 t30469)))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.left false 937500000000000000000000000
(.stop 47 t30587 t30465)
(.stop 63 t30588 t30465))
(.stop 47 t30578 t30465))
(.left true 1187480468750000000000000000
(.right true 213750000000000000000000000
(.stop 95 t30577 t30183)
(.stop 63 t30577 t30495))
(.stop 47 t30578 t30469)))))))
(.left true 2937187500000000000000000000
(.left false 875000000000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.stop 31 t30589 t30420)
(.right false 618750000000000000000000000
(.stop 31 t30589 t30465)
(.stop 31 t30589 t30469)))
(.right false 412500000000000000000000000
(.stop 23 t30590 t30420)
(.stop 23 t30590 t30498)))
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.stop 47 t30591 t30420)
(.right false 618750000000000000000000000
(.stop 47 t30591 t30465)
(.stop 47 t30591 t30469)))
(.right false 412500000000000000000000000
(.stop 23 t30592 t30420)
(.stop 31 t30592 t30498))))
(.left false 875000000000000000000000000
(.left true 3894921875000000000000000000
(.stop 23 t30593 t30502)
(.stop 23 t30594 t30502))
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 15 t30595 t30420)
(.stop 23 t30595 t30498))
(.left true 4429042968750000000000000000
(.stop 15 t30596 t30502)
(.stop 15 t30597 t30502))))))))

theorem tree01_ok : Route.test 92 359 62353813137495 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1463750000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t30409 t30254)
(.left true 358671875000000000000000000
(.stop 63 t30410 t30254)
(.stop 63 t30411 t30254)))
(.left false 125000000000000000000000000
(.right false 309375000000000000000000000
(.stop 95 t30409 t30255)
(.left true 358671875000000000000000000
(.stop 63 t30412 t30256)
(.stop 63 t30413 t30256)))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t30410 t30255)
(.stop 63 t30411 t30255))
(.left true 358671875000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t30448 t30256)
(.stop 95 t30449 t30256))
(.left true 450761718750000000000000000
(.stop 63 t30414 t30256)
(.stop 47 t30415 t30256))))))
(.left true 948046875000000000000000000
(.right false 206250000000000000000000000
(.stop 63 t30598 t30254)
(.left false 125000000000000000000000000
(.stop 47 t30416 t30599)
(.stop 47 t30418 t30599)))
(.stop 47 t30419 t30600)))
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t30421 t30257)
(.stop 63 t30421 t30258))
(.right false 103125000000000000000000000
(.stop 63 t30601 t30257)
(.stop 95 t30601 t30258)))
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t30428 t30257)
(.stop 95 t30428 t30258))
(.right false 103125000000000000000000000
(.stop 95 t30602 t30257)
(.left true 450761718750000000000000000
(.stop 95 t30429 t30258)
(.stop 63 t30430 t30258)))))
(.left false 375000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t30424 t30255)
(.stop 95 t30425 t30255))
(.left true 450761718750000000000000000
(.stop 63 t30422 t30255)
(.stop 63 t30423 t30255)))
(.left true 358671875000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t30424 t30256)
(.right false 360937500000000000000000000
(.stop 95 t30425 t30261)
(.stop 95 t30425 t30262)))
(.left true 450761718750000000000000000
(.left false 312500000000000000000000000
(.stop 63 t30426 t30256)
(.stop 95 t30427 t30256))
(.stop 63 t30423 t30256))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t30428 t30259)
(.left false 437500000000000000000000000
(.stop 95 t30431 t30260)
(.stop 95 t30432 t30260)))
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 63 t30433 t30255)
(.stop 95 t30434 t30255))
(.stop 95 t30430 t30255)))
(.left true 358671875000000000000000000
(.left false 437500000000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t30431 t30261)
(.stop 127 t30431 t30262))
(.right false 360937500000000000000000000
(.stop 127 t30432 t30261)
(.stop 159 t30432 t30262)))
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 95 t30433 t30256)
(.stop 127 t30434 t30256))
(.stop 159 t30430 t30256))))))
(.left true 948046875000000000000000000
(.left false 375000000000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t30437 t30254)
(.left true 745449218750000000000000000
(.stop 47 t30438 t30599)
(.stop 47 t30439 t30599)))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.stop 47 t30440 t30254)
(.stop 47 t30441 t30254))
(.left true 745449218750000000000000000
(.stop 95 t30440 t30599)
(.stop 47 t30441 t30599))))
(.left false 375000000000000000000000000
(.stop 31 t30442 t30600)
(.stop 47 t30443 t30600)))))
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t30412 t30263)
(.left false 62500000000000000000000000
(.stop 95 t30454 t30264)
(.right false 567187500000000000000000000
(.stop 95 t30455 t30265)
(.stop 95 t30455 t30266))))
(.right false 515625000000000000000000000
(.stop 95 t30413 t30263)
(.left true 450761718750000000000000000
(.stop 63 t30444 t30264)
(.stop 63 t30446 t30264))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t30448 t30263)
(.right false 464062500000000000000000000
(.stop 95 t30449 t30267)
(.stop 95 t30449 t30268)))
(.left false 187500000000000000000000000
(.right false 567187500000000000000000000
(.stop 95 t30448 t30265)
(.left false 156250000000000000000000000
(.stop 95 t30603 t30266)
(.stop 95 t30604 t30266)))
(.right false 567187500000000000000000000
(.stop 159 t30449 t30265)
(.left false 218750000000000000000000000
(.stop 127 t30460 t30266)
(.left true 303417968750000000000000000
(.stop 127 t30605 t30266)
(.stop 95 t30606 t30266))))))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t30414 t30263)
(.stop 63 t30415 t30263))
(.left true 450761718750000000000000000
(.left false 187500000000000000000000000
(.stop 63 t30450 t30264)
(.stop 95 t30451 t30264))
(.stop 63 t30415 t30264)))))
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 62500000000000000000000000
(.right false 670312500000000000000000000
(.stop 95 t30454 t30279)
(.stop 95 t30454 t30280))
(.right false 670312500000000000000000000
(.left true 303417968750000000000000000
(.stop 95 t30607 t30279)
(.stop 95 t30608 t30279))
(.left true 303417968750000000000000000
(.stop 127 t30607 t30280)
(.stop 95 t30608 t30280))))
(.left false 62500000000000000000000000
(.right false 773437500000000000000000000
(.left true 303417968750000000000000000
(.stop 95 t30609 t30283)
(.stop 95 t30610 t30283))
(.left true 303417968750000000000000000
(.left false 31250000000000000000000000
(.stop 95 t30611 t30285)
(.stop 95 t30612 t30285))
(.stop 95 t30610 t30285)))
(.right false 773437500000000000000000000
(.left true 303417968750000000000000000
(.left false 93750000000000000000000000
(.stop 95 t30613 t30283)
(.right true 298750000000000000000000000
(.stop 95 t30614 t30289)
(.stop 127 t30614 t30290)))
(.stop 127 t30608 t30283))
(.left true 303417968750000000000000000
(.left false 93750000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30613 t30291)
(.stop 127 t30613 t30292))
(.right true 298750000000000000000000000
(.stop 95 t30614 t30291)
(.right false 799218750000000000000000000
(.stop 127 t30614 t30293)
(.right true 315937500000000000000000000
(.stop 95 t30614 t30294)
(.stop 127 t30614 t30295)))))
(.left false 93750000000000000000000000
(.stop 95 t30615 t30285)
(.stop 127 t30616 t30285))))))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t30444 t30311)
(.stop 63 t30446 t30311))
(.left true 450761718750000000000000000
(.left false 62500000000000000000000000
(.stop 95 t30456 t30355)
(.stop 95 t30457 t30355))
(.stop 63 t30446 t30355))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.right false 670312500000000000000000000
(.left false 156250000000000000000000000
(.stop 127 t30603 t30279)
(.left true 303417968750000000000000000
(.stop 95 t30617 t30279)
(.stop 95 t30618 t30279)))
(.left false 156250000000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t30619 t30280)
(.stop 95 t30620 t30280))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30617 t30301)
(.stop 127 t30617 t30302))
(.stop 95 t30618 t30280))))
(.right false 670312500000000000000000000
(.left false 218750000000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t30621 t30279)
(.stop 95 t30622 t30279))
(.left true 303417968750000000000000000
(.stop 127 t30605 t30279)
(.stop 127 t30606 t30279)))
(.left false 218750000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30621 t30301)
(.right false 696093750000000000000000000
(.stop 127 t30621 t30307)
(.stop 127 t30621 t30308)))
(.stop 127 t30622 t30280))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30605 t30301)
(.right false 696093750000000000000000000
(.stop 127 t30605 t30307)
(.stop 159 t30605 t30308)))
(.stop 127 t30606 t30280)))))
(.left false 187500000000000000000000000
(.right false 773437500000000000000000000
(.left false 156250000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30619 t30289)
(.right false 747656250000000000000000000
(.stop 127 t30619 t30312)
(.stop 127 t30619 t30313)))
(.stop 127 t30620 t30283))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30617 t30289)
(.right false 747656250000000000000000000
(.stop 127 t30617 t30312)
(.right true 315937500000000000000000000
(.stop 95 t30617 t30314)
(.stop 159 t30617 t30316))))
(.stop 159 t30618 t30283)))
(.left false 156250000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30619 t30291)
(.right false 799218750000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t30619 t30318)
(.stop 159 t30619 t30320))
(.right true 315937500000000000000000000
(.stop 95 t30619 t30294)
(.left false 140625000000000000000000000
(.stop 127 t30623 t30295)
(.stop 159 t30624 t30295)))))
(.left true 326440429687500000000000000
(.stop 127 t30625 t30285)
(.stop 95 t30626 t30285)))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30617 t30291)
(.right false 799218750000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t30617 t30318)
(.left false 171875000000000000000000000
(.stop 127 t30627 t30320)
(.stop 159 t30628 t30320)))
(.right true 315937500000000000000000000
(.stop 95 t30617 t30294)
(.left false 171875000000000000000000000
(.right false 812109375000000000000000000
(.stop 127 t30627 t30629)
(.stop 159 t30627 t30630))
(.right false 812109375000000000000000000
(.stop 159 t30628 t30629)
(.stop 159 t30628 t30630))))))
(.left true 326440429687500000000000000
(.stop 127 t30631 t30285)
(.stop 95 t30632 t30285)))))
(.right false 773437500000000000000000000
(.left false 218750000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30621 t30289)
(.right false 747656250000000000000000000
(.stop 159 t30621 t30312)
(.right true 315937500000000000000000000
(.stop 95 t30621 t30314)
(.stop 159 t30621 t30316))))
(.left true 326440429687500000000000000
(.stop 127 t30633 t30283)
(.stop 95 t30634 t30283)))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30605 t30289)
(.right false 747656250000000000000000000
(.stop 191 t30605 t30312)
(.right true 315937500000000000000000000
(.stop 95 t30605 t30314)
(.stop 191 t30605 t30316))))
(.left true 326440429687500000000000000
(.stop 127 t30635 t30283)
(.stop 95 t30636 t30283))))
(.left false 218750000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30621 t30291)
(.right false 799218750000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t30621 t30318)
(.left false 203125000000000000000000000
(.stop 159 t30637 t30320)
(.stop 159 t30638 t30320)))
(.right true 315937500000000000000000000
(.stop 95 t30621 t30294)
(.left false 203125000000000000000000000
(.right false 812109375000000000000000000
(.stop 159 t30637 t30629)
(.stop 159 t30637 t30630))
(.stop 191 t30638 t30295)))))
(.left true 326440429687500000000000000
(.stop 159 t30633 t30285)
(.stop 95 t30634 t30285)))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30605 t30291)
(.right false 799218750000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t30605 t30318)
(.left false 234375000000000000000000000
(.stop 159 t30639 t30320)
(.stop 159 t30640 t30320)))
(.right true 315937500000000000000000000
(.stop 127 t30605 t30294)
(.left false 234375000000000000000000000
(.stop 159 t30639 t30295)
(.stop 159 t30640 t30295)))))
(.left true 326440429687500000000000000
(.stop 159 t30635 t30285)
(.stop 95 t30636 t30285)))))))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.left false 187500000000000000000000000
(.stop 95 t30450 t30311)
(.stop 95 t30451 t30311))
(.stop 95 t30415 t30311))
(.left true 450761718750000000000000000
(.left false 187500000000000000000000000
(.stop 95 t30450 t30355)
(.right false 773437500000000000000000000
(.stop 95 t30451 t30283)
(.stop 95 t30451 t30285)))
(.left false 187500000000000000000000000
(.stop 63 t30452 t30355)
(.stop 63 t30453 t30355)))))))
(.right false 618750000000000000000000000
(.left true 948046875000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t30416 t30641)
(.left true 745449218750000000000000000
(.stop 47 t30466 t30641)
(.stop 47 t30467 t30641)))
(.stop 47 t30419 t30641))
(.left true 948046875000000000000000000
(.left false 125000000000000000000000000
(.left true 745449218750000000000000000
(.stop 47 t30468 t30642)
(.stop 47 t30470 t30642))
(.left true 745449218750000000000000000
(.stop 63 t30466 t30642)
(.stop 47 t30467 t30642)))
(.stop 47 t30419 t30642))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.left false 312500000000000000000000000
(.right false 464062500000000000000000000
(.stop 95 t30424 t30267)
(.stop 127 t30424 t30268))
(.right false 464062500000000000000000000
(.stop 127 t30425 t30267)
(.stop 191 t30425 t30268)))
(.left false 312500000000000000000000000
(.right false 567187500000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t30643 t30265)
(.stop 95 t30644 t30265))
(.left true 303417968750000000000000000
(.stop 191 t30643 t30266)
(.stop 127 t30644 t30266)))
(.right false 567187500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t30479 t30265)
(.stop 127 t30480 t30265))
(.left true 303417968750000000000000000
(.stop 255 t30479 t30266)
(.stop 159 t30480 t30266)))))
(.right false 515625000000000000000000000
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t30426 t30263)
(.stop 63 t30473 t30263))
(.left true 450761718750000000000000000
(.stop 95 t30427 t30263)
(.stop 63 t30474 t30263)))
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t30426 t30264)
(.stop 63 t30473 t30264))
(.left true 450761718750000000000000000
(.stop 127 t30427 t30264)
(.stop 95 t30474 t30264)))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.left false 437500000000000000000000000
(.right false 464062500000000000000000000
(.stop 159 t30431 t30267)
(.left true 303417968750000000000000000
(.stop 127 t30485 t30268)
(.stop 127 t30486 t30268)))
(.right false 464062500000000000000000000
(.stop 191 t30432 t30267)
(.left true 303417968750000000000000000
(.stop 159 t30487 t30268)
(.stop 127 t30488 t30268))))
(.left false 437500000000000000000000000
(.right false 567187500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t30485 t30265)
(.stop 127 t30486 t30265))
(.left true 303417968750000000000000000
(.stop 191 t30485 t30266)
(.stop 159 t30486 t30266)))
(.right false 567187500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t30487 t30265)
(.stop 159 t30488 t30265))
(.left true 303417968750000000000000000
(.stop 159 t30487 t30266)
(.stop 159 t30488 t30266)))))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 127 t30433 t30263)
(.stop 127 t30434 t30263))
(.left false 437500000000000000000000000
(.stop 95 t30435 t30263)
(.stop 95 t30436 t30263)))
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 159 t30433 t30264)
(.stop 159 t30434 t30264))
(.left false 437500000000000000000000000
(.stop 95 t30435 t30264)
(.stop 95 t30436 t30264))))))
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 312500000000000000000000000
(.right false 670312500000000000000000000
(.left false 281250000000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t30645 t30279)
(.stop 127 t30646 t30279))
(.left true 303417968750000000000000000
(.stop 159 t30647 t30279)
(.stop 127 t30648 t30279)))
(.left false 281250000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30645 t30301)
(.stop 255 t30645 t30302))
(.stop 159 t30646 t30280))
(.left true 303417968750000000000000000
(.stop 255 t30647 t30280)
(.stop 159 t30648 t30280))))
(.right false 670312500000000000000000000
(.left true 303417968750000000000000000
(.left false 343750000000000000000000000
(.stop 159 t30649 t30279)
(.stop 159 t30650 t30279))
(.left false 343750000000000000000000000
(.stop 127 t30651 t30279)
(.stop 127 t30652 t30279)))
(.left true 303417968750000000000000000
(.left false 343750000000000000000000000
(.stop 159 t30649 t30280)
(.stop 159 t30650 t30280))
(.left false 343750000000000000000000000
(.stop 159 t30651 t30280)
(.stop 127 t30652 t30280)))))
(.left false 312500000000000000000000000
(.right false 773437500000000000000000000
(.left false 281250000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30645 t30289)
(.right false 747656250000000000000000000
(.stop 159 t30645 t30312)
(.stop 191 t30645 t30313)))
(.left true 326440429687500000000000000
(.stop 127 t30653 t30283)
(.stop 95 t30654 t30283)))
(.left true 303417968750000000000000000
(.stop 255 t30647 t30283)
(.stop 191 t30648 t30283)))
(.left false 281250000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30645 t30291)
(.right false 799218750000000000000000000
(.stop 191 t30645 t30293)
(.stop 191 t30645 t30338)))
(.left true 326440429687500000000000000
(.stop 159 t30653 t30285)
(.stop 127 t30654 t30285)))
(.left true 303417968750000000000000000
(.stop 255 t30647 t30285)
(.stop 255 t30648 t30285))))
(.right false 773437500000000000000000000
(.left true 303417968750000000000000000
(.left false 343750000000000000000000000
(.stop 159 t30649 t30283)
(.stop 159 t30650 t30283))
(.left false 343750000000000000000000000
(.stop 159 t30651 t30283)
(.stop 159 t30652 t30283)))
(.left true 303417968750000000000000000
(.left false 343750000000000000000000000
(.stop 159 t30649 t30285)
(.stop 159 t30650 t30285))
(.left false 343750000000000000000000000
(.stop 159 t30651 t30285)
(.stop 159 t30652 t30285))))))
(.left false 312500000000000000000000000
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.right false 670312500000000000000000000
(.stop 95 t30426 t30279)
(.stop 95 t30426 t30280))
(.stop 95 t30473 t30311))
(.left true 450761718750000000000000000
(.right false 773437500000000000000000000
(.stop 127 t30426 t30283)
(.stop 127 t30426 t30285))
(.stop 95 t30473 t30355)))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.right false 670312500000000000000000000
(.stop 95 t30427 t30279)
(.stop 127 t30427 t30280))
(.stop 95 t30474 t30311))
(.left true 450761718750000000000000000
(.left true 400112304687500000000000000
(.stop 159 t30483 t30355)
(.stop 127 t30484 t30355))
(.stop 95 t30474 t30355)))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.right false 670312500000000000000000000
(.left true 303417968750000000000000000
(.stop 191 t30485 t30279)
(.stop 159 t30486 t30279))
(.left true 303417968750000000000000000
(.stop 191 t30485 t30280)
(.stop 191 t30486 t30280)))
(.right false 670312500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t30487 t30279)
(.stop 159 t30488 t30279))
(.stop 255 t30432 t30280)))
(.left false 437500000000000000000000000
(.right false 773437500000000000000000000
(.left true 303417968750000000000000000
(.stop 191 t30485 t30283)
(.stop 191 t30486 t30283))
(.left true 303417968750000000000000000
(.stop 159 t30485 t30285)
(.stop 191 t30486 t30285)))
(.left true 303417968750000000000000000
(.stop 191 t30487 t30355)
(.stop 255 t30488 t30355))))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.left true 400112304687500000000000000
(.stop 127 t30475 t30311)
(.stop 127 t30476 t30311))
(.stop 255 t30434 t30311))
(.left false 437500000000000000000000000
(.left true 400112304687500000000000000
(.stop 159 t30475 t30355)
(.stop 127 t30476 t30355))
(.left true 400112304687500000000000000
(.stop 127 t30655 t30355)
(.stop 127 t30656 t30355))))
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t30435 t30311)
(.stop 127 t30436 t30311))
(.left false 437500000000000000000000000
(.stop 127 t30435 t30355)
(.stop 159 t30436 t30355)))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.stop 95 t30438 t30641)
(.stop 47 t30439 t30641))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 63 t30440 t30263)
(.stop 63 t30440 t30264))
(.stop 47 t30441 t30641)))
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 63 t30438 t30311)
(.stop 63 t30438 t30355))
(.stop 47 t30439 t30642))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 95 t30440 t30311)
(.stop 95 t30440 t30355))
(.stop 47 t30441 t30642))))
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.stop 31 t30442 t30641)
(.stop 47 t30443 t30641))
(.left false 375000000000000000000000000
(.stop 31 t30442 t30642)
(.stop 47 t30443 t30642)))))))
(.left true 2937187500000000000000000000
(.left false 250000000000000000000000000
(.right false 412500000000000000000000000
(.left true 2126796875000000000000000000
(.stop 23 t30496 t30600)
(.stop 23 t30497 t30600))
(.left true 2126796875000000000000000000
(.stop 31 t30496 t30657)
(.stop 23 t30497 t30657)))
(.right false 412500000000000000000000000
(.left true 2126796875000000000000000000
(.stop 31 t30499 t30600)
(.stop 23 t30500 t30600))
(.left true 2126796875000000000000000000
(.stop 47 t30499 t30657)
(.stop 23 t30500 t30657))))
(.left false 250000000000000000000000000
(.left true 3894921875000000000000000000
(.stop 23 t30501 t30658)
(.stop 23 t30503 t30658))
(.left true 3894921875000000000000000000
(.stop 31 t30504 t30658)
(.stop 23 t30505 t30658)))))
(.left false 750000000000000000000000000
(.left true 1463750000000000000000000000
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 625000000000000000000000000
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.stop 95 t30506 t30257)
(.right false 154687500000000000000000000
(.stop 95 t30506 t30358)
(.stop 95 t30506 t30359)))
(.right false 103125000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t30509 t30257)
(.stop 63 t30510 t30257))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 95 t30511 t30258)
(.stop 95 t30512 t30258))
(.stop 95 t30510 t30258))))
(.right false 103125000000000000000000000
(.left true 358671875000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t30514 t30257)
(.stop 95 t30515 t30257))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.stop 95 t30516 t30257)
(.stop 95 t30517 t30257))
(.left false 687500000000000000000000000
(.stop 63 t30518 t30257)
(.stop 63 t30519 t30257))))
(.left true 358671875000000000000000000
(.right false 154687500000000000000000000
(.stop 95 t30513 t30358)
(.left false 687500000000000000000000000
(.stop 95 t30514 t30359)
(.stop 95 t30515 t30359)))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.stop 95 t30516 t30258)
(.right false 154687500000000000000000000
(.stop 95 t30517 t30358)
(.stop 95 t30517 t30359)))
(.left false 687500000000000000000000000
(.stop 95 t30518 t30258)
(.stop 95 t30519 t30258))))))
(.left false 625000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t30507 t30259)
(.stop 95 t30508 t30259))
(.left false 562500000000000000000000000
(.stop 127 t30507 t30260)
(.stop 127 t30508 t30260)))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 95 t30511 t30255)
(.right false 257812500000000000000000000
(.stop 95 t30512 t30259)
(.stop 95 t30512 t30260)))
(.left false 562500000000000000000000000
(.stop 63 t30520 t30255)
(.stop 95 t30521 t30255))))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t30507 t30261)
(.left true 303417968750000000000000000
(.stop 127 t30659 t30261)
(.stop 127 t30660 t30261)))
(.left false 562500000000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t30661 t30262)
(.stop 127 t30662 t30262))
(.left true 303417968750000000000000000
(.stop 159 t30659 t30262)
(.stop 127 t30660 t30262))))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 127 t30511 t30256)
(.right false 360937500000000000000000000
(.stop 95 t30512 t30261)
(.stop 95 t30512 t30262)))
(.left false 562500000000000000000000000
(.stop 95 t30520 t30256)
(.stop 95 t30521 t30256)))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t30514 t30259)
(.right false 232031250000000000000000000
(.stop 95 t30515 t30380)
(.stop 127 t30515 t30381)))
(.left false 687500000000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t30663 t30260)
(.stop 127 t30664 t30260))
(.right false 283593750000000000000000000
(.stop 159 t30515 t30375)
(.stop 255 t30515 t30376))))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t30516 t30259)
(.stop 95 t30517 t30259))
(.left false 687500000000000000000000000
(.stop 95 t30516 t30260)
(.stop 95 t30517 t30260)))
(.left false 687500000000000000000000000
(.stop 95 t30518 t30255)
(.stop 159 t30519 t30255))))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.left false 687500000000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t30663 t30261)
(.stop 127 t30664 t30261))
(.left true 303417968750000000000000000
(.stop 255 t30665 t30261)
(.stop 159 t30666 t30261)))
(.left false 687500000000000000000000000
(.left true 303417968750000000000000000
(.stop 255 t30663 t30262)
(.stop 159 t30664 t30262))
(.left true 303417968750000000000000000
(.stop 319 t30665 t30262)
(.stop 191 t30666 t30262))))
(.left true 450761718750000000000000000
(.right false 360937500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t30516 t30261)
(.stop 127 t30517 t30261))
(.left false 687500000000000000000000000
(.stop 127 t30516 t30262)
(.stop 127 t30517 t30262)))
(.left false 687500000000000000000000000
(.stop 127 t30518 t30256)
(.stop 127 t30519 t30256)))))))
(.left true 948046875000000000000000000
(.left false 625000000000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.stop 63 t30523 t30254)
(.stop 47 t30524 t30254))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.stop 63 t30523 t30255)
(.stop 63 t30523 t30256))
(.stop 47 t30524 t30599)))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.stop 63 t30525 t30257)
(.stop 63 t30525 t30258))
(.stop 47 t30526 t30254))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.stop 95 t30525 t30255)
(.stop 95 t30525 t30256))
(.stop 63 t30526 t30599))))
(.left false 625000000000000000000000000
(.stop 63 t30529 t30600)
(.right false 206250000000000000000000000
(.stop 47 t30667 t30254)
(.stop 47 t30667 t30599)))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.left false 562500000000000000000000000
(.right false 464062500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t30661 t30267)
(.stop 127 t30662 t30267))
(.left true 303417968750000000000000000
(.stop 159 t30661 t30268)
(.stop 159 t30662 t30268)))
(.right false 464062500000000000000000000
(.left true 303417968750000000000000000
(.stop 191 t30659 t30267)
(.stop 159 t30660 t30267))
(.left true 303417968750000000000000000
(.stop 191 t30659 t30268)
(.stop 159 t30660 t30268))))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 159 t30511 t30263)
(.stop 159 t30512 t30263))
(.left false 562500000000000000000000000
(.stop 95 t30520 t30263)
(.stop 95 t30521 t30263))))
(.left true 358671875000000000000000000
(.left false 562500000000000000000000000
(.right false 567187500000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t30661 t30265)
(.stop 159 t30662 t30265))
(.stop 255 t30507 t30266))
(.right false 567187500000000000000000000
(.stop 255 t30508 t30265)
(.stop 191 t30508 t30266)))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 159 t30511 t30264)
(.stop 159 t30512 t30264))
(.left false 562500000000000000000000000
(.stop 95 t30520 t30264)
(.stop 127 t30521 t30264)))))
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right false 464062500000000000000000000
(.left false 687500000000000000000000000
(.left true 303417968750000000000000000
(.stop 191 t30663 t30267)
(.stop 159 t30664 t30267))
(.left true 303417968750000000000000000
(.stop 255 t30665 t30267)
(.stop 159 t30666 t30267)))
(.left false 687500000000000000000000000
(.left true 303417968750000000000000000
(.stop 191 t30663 t30268)
(.stop 159 t30664 t30268))
(.left true 303417968750000000000000000
(.stop 191 t30665 t30268)
(.stop 159 t30666 t30268))))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.stop 191 t30516 t30263)
(.stop 191 t30517 t30263))
(.left false 687500000000000000000000000
(.stop 127 t30518 t30263)
(.stop 127 t30519 t30263))))
(.left true 358671875000000000000000000
(.left false 687500000000000000000000000
(.right false 567187500000000000000000000
(.stop 255 t30514 t30265)
(.stop 159 t30514 t30266))
(.right false 567187500000000000000000000
(.stop 191 t30515 t30265)
(.stop 159 t30515 t30266)))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.stop 159 t30516 t30264)
(.stop 159 t30517 t30264))
(.left false 687500000000000000000000000
(.stop 127 t30518 t30264)
(.stop 127 t30519 t30264))))))
(.left false 625000000000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.right false 670312500000000000000000000
(.stop 191 t30507 t30279)
(.stop 159 t30507 t30280))
(.stop 255 t30508 t30311))
(.left false 562500000000000000000000000
(.stop 191 t30507 t30355)
(.stop 159 t30508 t30355)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t30511 t30311)
(.stop 159 t30512 t30311))
(.left false 562500000000000000000000000
(.stop 159 t30511 t30355)
(.stop 159 t30512 t30355)))
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t30520 t30311)
(.stop 127 t30521 t30311))
(.left false 562500000000000000000000000
(.stop 159 t30520 t30355)
(.stop 127 t30521 t30355)))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 191 t30514 t30311)
(.stop 191 t30515 t30311))
(.stop 255 t30513 t30355))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t30516 t30311)
(.stop 127 t30517 t30311))
(.left false 687500000000000000000000000
(.stop 127 t30516 t30355)
(.stop 127 t30517 t30355)))
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t30518 t30311)
(.stop 127 t30519 t30311))
(.left false 687500000000000000000000000
(.stop 127 t30518 t30355)
(.stop 127 t30519 t30355)))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 95 t30523 t30263)
(.stop 95 t30523 t30264))
(.stop 63 t30524 t30641))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 95 t30525 t30263)
(.stop 95 t30525 t30264))
(.stop 63 t30526 t30641)))
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 95 t30523 t30311)
(.stop 159 t30523 t30355))
(.stop 63 t30524 t30642))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 127 t30525 t30311)
(.left false 687500000000000000000000000
(.stop 95 t30527 t30355)
(.stop 95 t30528 t30355)))
(.stop 95 t30526 t30642))))
(.left false 625000000000000000000000000
(.right false 618750000000000000000000000
(.stop 47 t30529 t30641)
(.stop 47 t30529 t30642))
(.right false 618750000000000000000000000
(.stop 63 t30667 t30641)
(.stop 63 t30667 t30642))))))
(.left true 2937187500000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t30541 t30600)
(.stop 31 t30542 t30600))
(.left false 625000000000000000000000000
(.stop 23 t30541 t30657)
(.stop 31 t30542 t30657)))
(.right false 412500000000000000000000000
(.stop 31 t30543 t30600)
(.stop 31 t30543 t30657)))
(.left true 3894921875000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t30546 t30658)
(.stop 23 t30547 t30658))
(.left false 625000000000000000000000000
(.stop 15 t30548 t30658)
(.stop 15 t30549 t30658)))))
(.left true 1463750000000000000000000000
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.right false 103125000000000000000000000
(.left true 358671875000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t30550 t30257)
(.stop 95 t30551 t30257))
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.stop 95 t30553 t30257)
(.stop 95 t30554 t30257))
(.left false 812500000000000000000000000
(.stop 95 t30555 t30257)
(.stop 95 t30556 t30257))))
(.left true 358671875000000000000000000
(.right false 154687500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t30550 t30358)
(.stop 95 t30551 t30358))
(.left false 812500000000000000000000000
(.stop 127 t30550 t30359)
(.stop 127 t30551 t30359)))
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.right false 154687500000000000000000000
(.stop 95 t30553 t30358)
(.stop 95 t30553 t30359))
(.right false 154687500000000000000000000
(.stop 95 t30554 t30358)
(.stop 95 t30554 t30359)))
(.left false 812500000000000000000000000
(.stop 127 t30555 t30258)
(.right false 154687500000000000000000000
(.stop 95 t30556 t30358)
(.stop 95 t30556 t30359))))))
(.right false 103125000000000000000000000
(.left true 358671875000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t30557 t30257)
(.stop 95 t30558 t30257))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.stop 95 t30559 t30257)
(.stop 95 t30560 t30257))
(.left false 937500000000000000000000000
(.stop 127 t30561 t30257)
(.right false 51562500000000000000000000
(.stop 95 t30562 t30367)
(.stop 95 t30562 t30368)))))
(.left true 358671875000000000000000000
(.right false 154687500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t30557 t30358)
(.stop 95 t30558 t30358))
(.left false 937500000000000000000000000
(.right false 180468750000000000000000000
(.stop 95 t30557 t30369)
(.stop 127 t30557 t30370))
(.right false 180468750000000000000000000
(.stop 95 t30558 t30369)
(.stop 127 t30558 t30370))))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.right false 154687500000000000000000000
(.stop 95 t30559 t30358)
(.stop 95 t30559 t30359))
(.right false 154687500000000000000000000
(.stop 95 t30560 t30358)
(.stop 95 t30560 t30359)))
(.left false 937500000000000000000000000
(.right false 154687500000000000000000000
(.stop 95 t30561 t30358)
(.stop 95 t30561 t30359))
(.right false 154687500000000000000000000
(.stop 95 t30562 t30358)
(.stop 95 t30562 t30359)))))))
(.left false 875000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.left false 812500000000000000000000000
(.right false 232031250000000000000000000
(.stop 127 t30550 t30380)
(.stop 159 t30550 t30381))
(.right false 232031250000000000000000000
(.stop 127 t30551 t30380)
(.stop 159 t30551 t30381)))
(.left false 812500000000000000000000000
(.right false 283593750000000000000000000
(.stop 255 t30550 t30375)
(.left true 303417968750000000000000000
(.stop 127 t30668 t30376)
(.stop 127 t30669 t30376)))
(.right false 283593750000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t30670 t30375)
(.stop 127 t30671 t30375))
(.left true 303417968750000000000000000
(.stop 159 t30670 t30376)
(.stop 127 t30671 t30376)))))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t30553 t30259)
(.stop 95 t30554 t30259))
(.left false 812500000000000000000000000
(.stop 127 t30553 t30260)
(.stop 127 t30554 t30260)))
(.left false 812500000000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t30555 t30259)
(.stop 95 t30555 t30260))
(.right false 257812500000000000000000000
(.stop 95 t30556 t30259)
(.stop 95 t30556 t30260)))))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.left false 812500000000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t30550 t30383)
(.left true 303417968750000000000000000
(.stop 191 t30668 t30384)
(.stop 159 t30669 t30384)))
(.right true 298750000000000000000000000
(.stop 127 t30551 t30383)
(.right false 335156250000000000000000000
(.stop 191 t30551 t30672)
(.stop 255 t30551 t30673))))
(.left false 812500000000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t30550 t30365)
(.left true 303417968750000000000000000
(.stop 191 t30668 t30366)
(.stop 159 t30669 t30366)))
(.right true 298750000000000000000000000
(.stop 127 t30551 t30365)
(.left true 303417968750000000000000000
(.stop 191 t30670 t30366)
(.stop 159 t30671 t30366)))))
(.left true 450761718750000000000000000
(.right false 360937500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t30553 t30261)
(.stop 127 t30554 t30261))
(.left false 812500000000000000000000000
(.stop 127 t30553 t30262)
(.stop 127 t30554 t30262)))
(.left false 812500000000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t30555 t30261)
(.stop 95 t30555 t30262))
(.right false 360937500000000000000000000
(.stop 95 t30556 t30261)
(.stop 95 t30556 t30262))))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.left false 937500000000000000000000000
(.right false 232031250000000000000000000
(.stop 127 t30557 t30380)
(.stop 191 t30557 t30381))
(.right false 232031250000000000000000000
(.stop 127 t30558 t30380)
(.stop 255 t30558 t30381)))
(.left false 937500000000000000000000000
(.right false 283593750000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30557 t30674)
(.stop 159 t30557 t30675))
(.right true 298750000000000000000000000
(.stop 95 t30557 t30676)
(.stop 191 t30557 t30677)))
(.right false 283593750000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t30558 t30674)
(.stop 159 t30558 t30675))
(.right true 298750000000000000000000000
(.stop 95 t30558 t30676)
(.stop 191 t30558 t30677)))))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t30559 t30259)
(.stop 95 t30560 t30259))
(.left false 937500000000000000000000000
(.stop 127 t30559 t30260)
(.stop 127 t30560 t30260)))
(.left false 937500000000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t30561 t30259)
(.stop 95 t30561 t30260))
(.right false 257812500000000000000000000
(.stop 95 t30562 t30259)
(.stop 95 t30562 t30260)))))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.left false 937500000000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t30557 t30383)
(.right false 335156250000000000000000000
(.stop 255 t30557 t30672)
(.stop 255 t30557 t30673)))
(.right true 298750000000000000000000000
(.stop 127 t30558 t30383)
(.right false 335156250000000000000000000
(.stop 191 t30558 t30672)
(.stop 191 t30558 t30673))))
(.left false 937500000000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t30557 t30365)
(.left true 303417968750000000000000000
(.stop 191 t30678 t30366)
(.stop 159 t30679 t30366)))
(.right true 298750000000000000000000000
(.stop 127 t30558 t30365)
(.right false 386718750000000000000000000
(.stop 191 t30558 t30680)
(.stop 159 t30558 t30681)))))
(.left true 450761718750000000000000000
(.right false 360937500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t30559 t30261)
(.stop 127 t30560 t30261))
(.left false 937500000000000000000000000
(.stop 127 t30559 t30262)
(.stop 127 t30560 t30262)))
(.left false 937500000000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t30561 t30261)
(.stop 95 t30561 t30262))
(.right false 360937500000000000000000000
(.stop 95 t30562 t30261)
(.stop 95 t30562 t30262))))))))
(.left false 875000000000000000000000000
(.left true 948046875000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t30568 t30257)
(.stop 63 t30569 t30257))
(.left false 812500000000000000000000000
(.stop 63 t30568 t30258)
(.stop 63 t30569 t30258)))
(.stop 63 t30570 t30254))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.left false 812500000000000000000000000
(.stop 63 t30568 t30255)
(.stop 95 t30569 t30255))
(.stop 63 t30570 t30255))
(.left true 745449218750000000000000000
(.left false 812500000000000000000000000
(.stop 95 t30568 t30256)
(.stop 95 t30569 t30256))
(.stop 63 t30570 t30256))))
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t30571 t30254)
(.stop 31 t30572 t30254))
(.left true 1187480468750000000000000000
(.stop 47 t30571 t30599)
(.stop 31 t30572 t30599))))
(.left true 948046875000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t30573 t30257)
(.stop 95 t30574 t30257))
(.left false 937500000000000000000000000
(.stop 95 t30573 t30258)
(.stop 95 t30574 t30258)))
(.left false 937500000000000000000000000
(.stop 63 t30575 t30254)
(.stop 63 t30576 t30254)))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.left false 937500000000000000000000000
(.stop 95 t30573 t30255)
(.stop 95 t30574 t30255))
(.stop 95 t30586 t30255))
(.left true 745449218750000000000000000
(.left false 937500000000000000000000000
(.stop 95 t30573 t30256)
(.stop 95 t30574 t30256))
(.stop 95 t30586 t30256))))
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t30577 t30254)
(.stop 31 t30578 t30254))
(.left true 1187480468750000000000000000
(.stop 47 t30577 t30599)
(.stop 31 t30578 t30599))))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 875000000000000000000000000
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right false 464062500000000000000000000
(.left false 812500000000000000000000000
(.left true 303417968750000000000000000
(.stop 255 t30668 t30267)
(.stop 191 t30669 t30267))
(.right true 298750000000000000000000000
(.stop 127 t30551 t30682)
(.stop 319 t30551 t30683)))
(.left false 812500000000000000000000000
(.stop 319 t30550 t30268)
(.stop 255 t30551 t30268)))
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.right false 464062500000000000000000000
(.stop 127 t30553 t30267)
(.stop 127 t30553 t30268))
(.right false 464062500000000000000000000
(.stop 127 t30554 t30267)
(.stop 127 t30554 t30268)))
(.left false 812500000000000000000000000
(.stop 127 t30555 t30263)
(.stop 127 t30556 t30263))))
(.left true 358671875000000000000000000
(.left false 812500000000000000000000000
(.right false 567187500000000000000000000
(.stop 191 t30550 t30265)
(.stop 159 t30550 t30266))
(.right false 567187500000000000000000000
(.stop 159 t30551 t30265)
(.stop 159 t30551 t30266)))
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.stop 159 t30553 t30264)
(.stop 127 t30554 t30264))
(.left false 812500000000000000000000000
(.stop 127 t30555 t30264)
(.stop 127 t30556 t30264)))))
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right false 464062500000000000000000000
(.left false 937500000000000000000000000
(.right true 298750000000000000000000000
(.stop 127 t30557 t30682)
(.stop 255 t30557 t30683))
(.stop 319 t30558 t30267))
(.left false 937500000000000000000000000
(.stop 191 t30557 t30268)
(.stop 191 t30558 t30268)))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.right false 464062500000000000000000000
(.stop 127 t30559 t30267)
(.stop 127 t30559 t30268))
(.right false 464062500000000000000000000
(.stop 127 t30560 t30267)
(.stop 127 t30560 t30268)))
(.left false 937500000000000000000000000
(.stop 127 t30561 t30263)
(.stop 127 t30562 t30263))))
(.left true 358671875000000000000000000
(.right false 567187500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t30557 t30265)
(.stop 159 t30558 t30265))
(.stop 191 t30567 t30266))
(.left true 450761718750000000000000000
(.left false 937500000000000000000000000
(.stop 127 t30559 t30264)
(.stop 127 t30560 t30264))
(.stop 191 t30580 t30264)))))
(.left false 875000000000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t30550 t30311)
(.stop 159 t30551 t30311))
(.stop 159 t30552 t30355))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.stop 159 t30566 t30311)
(.left false 812500000000000000000000000
(.stop 127 t30555 t30311)
(.stop 127 t30556 t30311)))
(.left true 450761718750000000000000000
(.stop 159 t30566 t30355)
(.stop 159 t30581 t30355))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.stop 255 t30567 t30311)
(.stop 159 t30567 t30355))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.stop 159 t30579 t30311)
(.stop 127 t30580 t30311))
(.left true 450761718750000000000000000
(.stop 127 t30579 t30355)
(.stop 127 t30580 t30355))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 875000000000000000000000000
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 159 t30684 t30263)
(.stop 159 t30684 t30264))
(.right false 515625000000000000000000000
(.stop 63 t30570 t30263)
(.stop 63 t30570 t30264)))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t30573 t30263)
(.stop 95 t30574 t30263))
(.stop 159 t30685 t30264))
(.right false 515625000000000000000000000
(.stop 95 t30586 t30263)
(.stop 95 t30586 t30264))))
(.left false 875000000000000000000000000
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 159 t30684 t30311)
(.stop 159 t30684 t30355))
(.stop 95 t30570 t30642))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 127 t30685 t30311)
(.stop 127 t30685 t30355))
(.right false 721875000000000000000000000
(.stop 95 t30586 t30311)
(.stop 95 t30586 t30355)))))
(.left false 875000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t30571 t30641)
(.stop 31 t30572 t30641))
(.left true 1187480468750000000000000000
(.stop 47 t30571 t30642)
(.stop 31 t30572 t30642)))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 63 t30577 t30641)
(.stop 31 t30578 t30641))
(.left true 1187480468750000000000000000
(.stop 47 t30577 t30642)
(.stop 31 t30578 t30642)))))))
(.left true 2937187500000000000000000000
(.left false 875000000000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.stop 31 t30589 t30600)
(.stop 47 t30589 t30657))
(.right false 412500000000000000000000000
(.stop 23 t30590 t30600)
(.stop 23 t30590 t30657)))
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left true 1776855468750000000000000000
(.stop 31 t30686 t30600)
(.stop 23 t30687 t30600))
(.right false 618750000000000000000000000
(.stop 31 t30591 t30641)
(.stop 31 t30591 t30642)))
(.right false 412500000000000000000000000
(.stop 23 t30592 t30600)
(.stop 23 t30592 t30657))))
(.left false 875000000000000000000000000
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 15 t30593 t30600)
(.stop 15 t30593 t30657))
(.right false 412500000000000000000000000
(.stop 15 t30594 t30600)
(.stop 11 t30594 t30657)))
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 15 t30595 t30600)
(.stop 15 t30595 t30657))
(.right false 412500000000000000000000000
(.stop 15 t30688 t30600)
(.stop 15 t30688 t30657))))))))

theorem tree00_ok : Route.test 92 359 62353813137495 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R058
