import Subthree.CheckedTree
import Subthree.Sides.Part250
import Subthree.Sides.Part251
import Subthree.Sides.Part252
import Subthree.Sides.Part253
import Subthree.Sides.Part254
import Subthree.Sides.Part255
import Subthree.Sides.Part256
import Subthree.Sides.Part257

/-! All 3555 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R037
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b2,12,6,0,85945105,60478495700374⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨240,92,0,0⟩
def gy : Grid := ⟨120,92,0,0⟩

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

def t19150 : Card gx false := ⟨Group250.side19150,Group250.side19150_sound⟩
def t19151 : Card gy true := ⟨Group250.side19151,Group250.side19151_sound⟩
def t19152 : Card gx false := ⟨Group250.side19152,Group250.side19152_sound⟩
def t19153 : Card gy true := ⟨Group250.side19153,Group250.side19153_sound⟩
def t19154 : Card gx false := ⟨Group250.side19154,Group250.side19154_sound⟩
def t19155 : Card gy true := ⟨Group250.side19155,Group250.side19155_sound⟩
def t19156 : Card gx false := ⟨Group250.side19156,Group250.side19156_sound⟩
def t19157 : Card gy true := ⟨Group250.side19157,Group250.side19157_sound⟩
def t19158 : Card gy true := ⟨Group250.side19158,Group250.side19158_sound⟩
def t19159 : Card gy true := ⟨Group250.side19159,Group250.side19159_sound⟩
def t19160 : Card gy true := ⟨Group250.side19160,Group250.side19160_sound⟩
def t19161 : Card gy true := ⟨Group250.side19161,Group250.side19161_sound⟩
def t19162 : Card gy true := ⟨Group250.side19162,Group250.side19162_sound⟩
def t19163 : Card gx false := ⟨Group250.side19163,Group250.side19163_sound⟩
def t19164 : Card gy true := ⟨Group250.side19164,Group250.side19164_sound⟩
def t19165 : Card gy true := ⟨Group250.side19165,Group250.side19165_sound⟩
def t19166 : Card gx false := ⟨Group250.side19166,Group250.side19166_sound⟩
def t19167 : Card gx false := ⟨Group250.side19167,Group250.side19167_sound⟩
def t19168 : Card gx false := ⟨Group250.side19168,Group250.side19168_sound⟩
def t19169 : Card gx false := ⟨Group250.side19169,Group250.side19169_sound⟩
def t19170 : Card gx false := ⟨Group250.side19170,Group250.side19170_sound⟩
def t19171 : Card gy true := ⟨Group250.side19171,Group250.side19171_sound⟩
def t19172 : Card gy true := ⟨Group250.side19172,Group250.side19172_sound⟩
def t19173 : Card gx false := ⟨Group250.side19173,Group250.side19173_sound⟩
def t19174 : Card gy true := ⟨Group250.side19174,Group250.side19174_sound⟩
def t19175 : Card gx false := ⟨Group250.side19175,Group250.side19175_sound⟩
def t19176 : Card gy true := ⟨Group250.side19176,Group250.side19176_sound⟩
def t19177 : Card gy true := ⟨Group250.side19177,Group250.side19177_sound⟩
def t19178 : Card gy true := ⟨Group250.side19178,Group250.side19178_sound⟩
def t19179 : Card gx false := ⟨Group250.side19179,Group250.side19179_sound⟩
def t19180 : Card gx false := ⟨Group250.side19180,Group250.side19180_sound⟩
def t19181 : Card gx false := ⟨Group250.side19181,Group250.side19181_sound⟩
def t19182 : Card gx false := ⟨Group250.side19182,Group250.side19182_sound⟩
def t19183 : Card gy true := ⟨Group250.side19183,Group250.side19183_sound⟩
def t19184 : Card gy true := ⟨Group250.side19184,Group250.side19184_sound⟩
def t19185 : Card gy true := ⟨Group250.side19185,Group250.side19185_sound⟩
def t19186 : Card gy true := ⟨Group250.side19186,Group250.side19186_sound⟩
def t19187 : Card gy true := ⟨Group250.side19187,Group250.side19187_sound⟩
def t19188 : Card gy true := ⟨Group250.side19188,Group250.side19188_sound⟩
def t19189 : Card gy true := ⟨Group250.side19189,Group250.side19189_sound⟩
def t19190 : Card gx false := ⟨Group250.side19190,Group250.side19190_sound⟩
def t19191 : Card gx false := ⟨Group250.side19191,Group250.side19191_sound⟩
def t19192 : Card gx false := ⟨Group250.side19192,Group250.side19192_sound⟩
def t19193 : Card gx false := ⟨Group250.side19193,Group250.side19193_sound⟩
def t19194 : Card gy true := ⟨Group250.side19194,Group250.side19194_sound⟩
def t19195 : Card gy true := ⟨Group250.side19195,Group250.side19195_sound⟩
def t19196 : Card gx false := ⟨Group250.side19196,Group250.side19196_sound⟩
def t19197 : Card gx false := ⟨Group250.side19197,Group250.side19197_sound⟩
def t19198 : Card gx false := ⟨Group250.side19198,Group250.side19198_sound⟩
def t19199 : Card gx false := ⟨Group250.side19199,Group250.side19199_sound⟩
def t19200 : Card gy true := ⟨Group250.side19200,Group250.side19200_sound⟩
def t19201 : Card gy true := ⟨Group250.side19201,Group250.side19201_sound⟩
def t19202 : Card gx false := ⟨Group250.side19202,Group250.side19202_sound⟩
def t19203 : Card gx false := ⟨Group250.side19203,Group250.side19203_sound⟩
def t19204 : Card gx false := ⟨Group250.side19204,Group250.side19204_sound⟩
def t19205 : Card gx false := ⟨Group250.side19205,Group250.side19205_sound⟩
def t19206 : Card gy true := ⟨Group250.side19206,Group250.side19206_sound⟩
def t19207 : Card gy true := ⟨Group250.side19207,Group250.side19207_sound⟩
def t19208 : Card gy true := ⟨Group250.side19208,Group250.side19208_sound⟩
def t19209 : Card gy true := ⟨Group250.side19209,Group250.side19209_sound⟩
def t19210 : Card gy true := ⟨Group250.side19210,Group250.side19210_sound⟩
def t19211 : Card gy true := ⟨Group250.side19211,Group250.side19211_sound⟩
def t19212 : Card gx false := ⟨Group250.side19212,Group250.side19212_sound⟩
def t19213 : Card gx false := ⟨Group250.side19213,Group250.side19213_sound⟩
def t19214 : Card gx false := ⟨Group250.side19214,Group250.side19214_sound⟩
def t19215 : Card gx false := ⟨Group250.side19215,Group250.side19215_sound⟩
def t19216 : Card gx false := ⟨Group250.side19216,Group250.side19216_sound⟩
def t19217 : Card gx false := ⟨Group250.side19217,Group250.side19217_sound⟩
def t19218 : Card gx false := ⟨Group250.side19218,Group250.side19218_sound⟩
def t19219 : Card gx false := ⟨Group250.side19219,Group250.side19219_sound⟩
def t19220 : Card gx false := ⟨Group251.side19220,Group251.side19220_sound⟩
def t19221 : Card gy true := ⟨Group251.side19221,Group251.side19221_sound⟩
def t19222 : Card gy true := ⟨Group251.side19222,Group251.side19222_sound⟩
def t19223 : Card gx false := ⟨Group251.side19223,Group251.side19223_sound⟩
def t19224 : Card gx false := ⟨Group251.side19224,Group251.side19224_sound⟩
def t19225 : Card gx false := ⟨Group251.side19225,Group251.side19225_sound⟩
def t19226 : Card gx false := ⟨Group251.side19226,Group251.side19226_sound⟩
def t19227 : Card gx false := ⟨Group251.side19227,Group251.side19227_sound⟩
def t19228 : Card gx false := ⟨Group251.side19228,Group251.side19228_sound⟩
def t19229 : Card gx false := ⟨Group251.side19229,Group251.side19229_sound⟩
def t19230 : Card gy true := ⟨Group251.side19230,Group251.side19230_sound⟩
def t19231 : Card gy true := ⟨Group251.side19231,Group251.side19231_sound⟩
def t19232 : Card gx false := ⟨Group251.side19232,Group251.side19232_sound⟩
def t19233 : Card gx false := ⟨Group251.side19233,Group251.side19233_sound⟩
def t19234 : Card gx false := ⟨Group251.side19234,Group251.side19234_sound⟩
def t19235 : Card gx false := ⟨Group251.side19235,Group251.side19235_sound⟩
def t19236 : Card gx false := ⟨Group251.side19236,Group251.side19236_sound⟩
def t19237 : Card gx false := ⟨Group251.side19237,Group251.side19237_sound⟩
def t19238 : Card gx false := ⟨Group251.side19238,Group251.side19238_sound⟩
def t19239 : Card gx false := ⟨Group251.side19239,Group251.side19239_sound⟩
def t19240 : Card gx false := ⟨Group251.side19240,Group251.side19240_sound⟩
def t19241 : Card gx false := ⟨Group251.side19241,Group251.side19241_sound⟩
def t19242 : Card gx false := ⟨Group251.side19242,Group251.side19242_sound⟩
def t19243 : Card gx false := ⟨Group251.side19243,Group251.side19243_sound⟩
def t19244 : Card gx false := ⟨Group251.side19244,Group251.side19244_sound⟩
def t19245 : Card gx false := ⟨Group251.side19245,Group251.side19245_sound⟩
def t19246 : Card gx false := ⟨Group251.side19246,Group251.side19246_sound⟩
def t19247 : Card gy true := ⟨Group251.side19247,Group251.side19247_sound⟩
def t19248 : Card gx false := ⟨Group251.side19248,Group251.side19248_sound⟩
def t19249 : Card gx false := ⟨Group251.side19249,Group251.side19249_sound⟩
def t19250 : Card gx false := ⟨Group251.side19250,Group251.side19250_sound⟩
def t19251 : Card gx false := ⟨Group251.side19251,Group251.side19251_sound⟩
def t19252 : Card gx false := ⟨Group251.side19252,Group251.side19252_sound⟩
def t19253 : Card gx false := ⟨Group251.side19253,Group251.side19253_sound⟩
def t19254 : Card gx false := ⟨Group251.side19254,Group251.side19254_sound⟩
def t19255 : Card gx false := ⟨Group251.side19255,Group251.side19255_sound⟩
def t19256 : Card gx false := ⟨Group251.side19256,Group251.side19256_sound⟩
def t19257 : Card gx false := ⟨Group251.side19257,Group251.side19257_sound⟩
def t19258 : Card gx false := ⟨Group251.side19258,Group251.side19258_sound⟩
def t19259 : Card gx false := ⟨Group251.side19259,Group251.side19259_sound⟩
def t19260 : Card gx false := ⟨Group251.side19260,Group251.side19260_sound⟩
def t19261 : Card gx false := ⟨Group251.side19261,Group251.side19261_sound⟩
def t19262 : Card gx false := ⟨Group251.side19262,Group251.side19262_sound⟩
def t19263 : Card gx false := ⟨Group251.side19263,Group251.side19263_sound⟩
def t19264 : Card gx false := ⟨Group251.side19264,Group251.side19264_sound⟩
def t19265 : Card gx false := ⟨Group251.side19265,Group251.side19265_sound⟩
def t19266 : Card gx false := ⟨Group251.side19266,Group251.side19266_sound⟩
def t19267 : Card gx false := ⟨Group251.side19267,Group251.side19267_sound⟩
def t19268 : Card gx false := ⟨Group251.side19268,Group251.side19268_sound⟩
def t19269 : Card gx false := ⟨Group251.side19269,Group251.side19269_sound⟩
def t19270 : Card gx false := ⟨Group251.side19270,Group251.side19270_sound⟩
def t19271 : Card gx false := ⟨Group251.side19271,Group251.side19271_sound⟩
def t19272 : Card gx false := ⟨Group251.side19272,Group251.side19272_sound⟩
def t19273 : Card gx false := ⟨Group251.side19273,Group251.side19273_sound⟩
def t19274 : Card gx false := ⟨Group251.side19274,Group251.side19274_sound⟩
def t19275 : Card gx false := ⟨Group251.side19275,Group251.side19275_sound⟩
def t19276 : Card gx false := ⟨Group251.side19276,Group251.side19276_sound⟩
def t19277 : Card gx false := ⟨Group251.side19277,Group251.side19277_sound⟩
def t19278 : Card gx false := ⟨Group251.side19278,Group251.side19278_sound⟩
def t19279 : Card gx false := ⟨Group251.side19279,Group251.side19279_sound⟩
def t19280 : Card gx false := ⟨Group251.side19280,Group251.side19280_sound⟩
def t19281 : Card gx false := ⟨Group251.side19281,Group251.side19281_sound⟩
def t19282 : Card gx false := ⟨Group251.side19282,Group251.side19282_sound⟩
def t19283 : Card gx false := ⟨Group251.side19283,Group251.side19283_sound⟩
def t19284 : Card gx false := ⟨Group251.side19284,Group251.side19284_sound⟩
def t19285 : Card gx false := ⟨Group251.side19285,Group251.side19285_sound⟩
def t19286 : Card gx false := ⟨Group251.side19286,Group251.side19286_sound⟩
def t19287 : Card gx false := ⟨Group251.side19287,Group251.side19287_sound⟩
def t19288 : Card gy true := ⟨Group251.side19288,Group251.side19288_sound⟩
def t19289 : Card gx false := ⟨Group251.side19289,Group251.side19289_sound⟩
def t19290 : Card gx false := ⟨Group251.side19290,Group251.side19290_sound⟩
def t19291 : Card gx false := ⟨Group251.side19291,Group251.side19291_sound⟩
def t19292 : Card gx false := ⟨Group251.side19292,Group251.side19292_sound⟩
def t19293 : Card gx false := ⟨Group251.side19293,Group251.side19293_sound⟩
def t19294 : Card gx false := ⟨Group251.side19294,Group251.side19294_sound⟩
def t19295 : Card gx false := ⟨Group251.side19295,Group251.side19295_sound⟩
def t19296 : Card gx false := ⟨Group251.side19296,Group251.side19296_sound⟩
def t19297 : Card gx false := ⟨Group251.side19297,Group251.side19297_sound⟩
def t19298 : Card gx false := ⟨Group251.side19298,Group251.side19298_sound⟩
def t19299 : Card gx false := ⟨Group251.side19299,Group251.side19299_sound⟩
def t19300 : Card gx false := ⟨Group251.side19300,Group251.side19300_sound⟩
def t19301 : Card gx false := ⟨Group251.side19301,Group251.side19301_sound⟩
def t19302 : Card gx false := ⟨Group251.side19302,Group251.side19302_sound⟩
def t19303 : Card gx false := ⟨Group251.side19303,Group251.side19303_sound⟩
def t19304 : Card gy true := ⟨Group251.side19304,Group251.side19304_sound⟩
def t19305 : Card gy true := ⟨Group251.side19305,Group251.side19305_sound⟩
def t19306 : Card gx false := ⟨Group251.side19306,Group251.side19306_sound⟩
def t19307 : Card gx false := ⟨Group251.side19307,Group251.side19307_sound⟩
def t19308 : Card gy true := ⟨Group251.side19308,Group251.side19308_sound⟩
def t19309 : Card gy true := ⟨Group251.side19309,Group251.side19309_sound⟩
def t19310 : Card gy true := ⟨Group251.side19310,Group251.side19310_sound⟩
def t19311 : Card gy true := ⟨Group251.side19311,Group251.side19311_sound⟩
def t19312 : Card gx false := ⟨Group251.side19312,Group251.side19312_sound⟩
def t19313 : Card gx false := ⟨Group251.side19313,Group251.side19313_sound⟩
def t19314 : Card gx false := ⟨Group251.side19314,Group251.side19314_sound⟩
def t19315 : Card gx false := ⟨Group251.side19315,Group251.side19315_sound⟩
def t19316 : Card gx false := ⟨Group251.side19316,Group251.side19316_sound⟩
def t19317 : Card gx false := ⟨Group251.side19317,Group251.side19317_sound⟩
def t19318 : Card gx false := ⟨Group251.side19318,Group251.side19318_sound⟩
def t19319 : Card gx false := ⟨Group251.side19319,Group251.side19319_sound⟩
def t19320 : Card gx false := ⟨Group251.side19320,Group251.side19320_sound⟩
def t19321 : Card gx false := ⟨Group251.side19321,Group251.side19321_sound⟩
def t19322 : Card gx false := ⟨Group251.side19322,Group251.side19322_sound⟩
def t19323 : Card gx false := ⟨Group251.side19323,Group251.side19323_sound⟩
def t19324 : Card gx false := ⟨Group251.side19324,Group251.side19324_sound⟩
def t19325 : Card gx false := ⟨Group251.side19325,Group251.side19325_sound⟩
def t19326 : Card gx false := ⟨Group251.side19326,Group251.side19326_sound⟩
def t19327 : Card gx false := ⟨Group251.side19327,Group251.side19327_sound⟩
def t19328 : Card gx false := ⟨Group251.side19328,Group251.side19328_sound⟩
def t19329 : Card gx false := ⟨Group251.side19329,Group251.side19329_sound⟩
def t19330 : Card gx false := ⟨Group251.side19330,Group251.side19330_sound⟩
def t19331 : Card gy true := ⟨Group252.side19331,Group252.side19331_sound⟩
def t19332 : Card gy true := ⟨Group252.side19332,Group252.side19332_sound⟩
def t19333 : Card gx false := ⟨Group252.side19333,Group252.side19333_sound⟩
def t19334 : Card gx false := ⟨Group252.side19334,Group252.side19334_sound⟩
def t19335 : Card gx false := ⟨Group252.side19335,Group252.side19335_sound⟩
def t19336 : Card gx false := ⟨Group252.side19336,Group252.side19336_sound⟩
def t19337 : Card gx false := ⟨Group252.side19337,Group252.side19337_sound⟩
def t19338 : Card gx false := ⟨Group252.side19338,Group252.side19338_sound⟩
def t19339 : Card gy true := ⟨Group252.side19339,Group252.side19339_sound⟩
def t19340 : Card gy true := ⟨Group252.side19340,Group252.side19340_sound⟩
def t19341 : Card gy true := ⟨Group252.side19341,Group252.side19341_sound⟩
def t19342 : Card gy true := ⟨Group252.side19342,Group252.side19342_sound⟩
def t19343 : Card gx false := ⟨Group252.side19343,Group252.side19343_sound⟩
def t19344 : Card gx false := ⟨Group252.side19344,Group252.side19344_sound⟩
def t19345 : Card gy true := ⟨Group252.side19345,Group252.side19345_sound⟩
def t19346 : Card gx false := ⟨Group252.side19346,Group252.side19346_sound⟩
def t19347 : Card gy true := ⟨Group252.side19347,Group252.side19347_sound⟩
def t19348 : Card gx false := ⟨Group252.side19348,Group252.side19348_sound⟩
def t19349 : Card gx false := ⟨Group252.side19349,Group252.side19349_sound⟩
def t19350 : Card gy true := ⟨Group252.side19350,Group252.side19350_sound⟩
def t19351 : Card gy true := ⟨Group252.side19351,Group252.side19351_sound⟩
def t19352 : Card gx false := ⟨Group252.side19352,Group252.side19352_sound⟩
def t19353 : Card gx false := ⟨Group252.side19353,Group252.side19353_sound⟩
def t19354 : Card gx false := ⟨Group252.side19354,Group252.side19354_sound⟩
def t19355 : Card gx false := ⟨Group252.side19355,Group252.side19355_sound⟩
def t19356 : Card gy true := ⟨Group252.side19356,Group252.side19356_sound⟩
def t19357 : Card gy true := ⟨Group252.side19357,Group252.side19357_sound⟩
def t19358 : Card gy true := ⟨Group252.side19358,Group252.side19358_sound⟩
def t19359 : Card gy true := ⟨Group252.side19359,Group252.side19359_sound⟩
def t19360 : Card gx false := ⟨Group252.side19360,Group252.side19360_sound⟩
def t19361 : Card gx false := ⟨Group252.side19361,Group252.side19361_sound⟩
def t19362 : Card gy true := ⟨Group252.side19362,Group252.side19362_sound⟩
def t19363 : Card gy true := ⟨Group252.side19363,Group252.side19363_sound⟩
def t19364 : Card gx false := ⟨Group252.side19364,Group252.side19364_sound⟩
def t19365 : Card gx false := ⟨Group252.side19365,Group252.side19365_sound⟩
def t19366 : Card gx false := ⟨Group252.side19366,Group252.side19366_sound⟩
def t19367 : Card gx false := ⟨Group252.side19367,Group252.side19367_sound⟩
def t19368 : Card gx false := ⟨Group252.side19368,Group252.side19368_sound⟩
def t19369 : Card gx false := ⟨Group252.side19369,Group252.side19369_sound⟩
def t19370 : Card gx false := ⟨Group252.side19370,Group252.side19370_sound⟩
def t19371 : Card gx false := ⟨Group252.side19371,Group252.side19371_sound⟩
def t19372 : Card gx false := ⟨Group252.side19372,Group252.side19372_sound⟩
def t19373 : Card gx false := ⟨Group252.side19373,Group252.side19373_sound⟩
def t19374 : Card gx false := ⟨Group252.side19374,Group252.side19374_sound⟩
def t19375 : Card gx false := ⟨Group252.side19375,Group252.side19375_sound⟩
def t19376 : Card gx false := ⟨Group252.side19376,Group252.side19376_sound⟩
def t19377 : Card gx false := ⟨Group252.side19377,Group252.side19377_sound⟩
def t19378 : Card gx false := ⟨Group252.side19378,Group252.side19378_sound⟩
def t19379 : Card gx false := ⟨Group252.side19379,Group252.side19379_sound⟩
def t19380 : Card gx false := ⟨Group252.side19380,Group252.side19380_sound⟩
def t19381 : Card gy true := ⟨Group252.side19381,Group252.side19381_sound⟩
def t19382 : Card gy true := ⟨Group252.side19382,Group252.side19382_sound⟩
def t19383 : Card gx false := ⟨Group252.side19383,Group252.side19383_sound⟩
def t19384 : Card gx false := ⟨Group252.side19384,Group252.side19384_sound⟩
def t19385 : Card gx false := ⟨Group252.side19385,Group252.side19385_sound⟩
def t19386 : Card gx false := ⟨Group252.side19386,Group252.side19386_sound⟩
def t19387 : Card gx false := ⟨Group252.side19387,Group252.side19387_sound⟩
def t19388 : Card gx false := ⟨Group252.side19388,Group252.side19388_sound⟩
def t19389 : Card gx false := ⟨Group252.side19389,Group252.side19389_sound⟩
def t19390 : Card gx false := ⟨Group252.side19390,Group252.side19390_sound⟩
def t19391 : Card gx false := ⟨Group252.side19391,Group252.side19391_sound⟩
def t19392 : Card gx false := ⟨Group252.side19392,Group252.side19392_sound⟩
def t19393 : Card gx false := ⟨Group252.side19393,Group252.side19393_sound⟩
def t19394 : Card gy true := ⟨Group252.side19394,Group252.side19394_sound⟩
def t19395 : Card gy true := ⟨Group252.side19395,Group252.side19395_sound⟩
def t19396 : Card gx false := ⟨Group252.side19396,Group252.side19396_sound⟩
def t19397 : Card gx false := ⟨Group252.side19397,Group252.side19397_sound⟩
def t19398 : Card gx false := ⟨Group252.side19398,Group252.side19398_sound⟩
def t19399 : Card gx false := ⟨Group252.side19399,Group252.side19399_sound⟩
def t19400 : Card gx false := ⟨Group252.side19400,Group252.side19400_sound⟩
def t19401 : Card gx false := ⟨Group252.side19401,Group252.side19401_sound⟩
def t19402 : Card gx false := ⟨Group252.side19402,Group252.side19402_sound⟩
def t19403 : Card gy true := ⟨Group252.side19403,Group252.side19403_sound⟩
def t19404 : Card gy true := ⟨Group252.side19404,Group252.side19404_sound⟩
def t19405 : Card gx false := ⟨Group252.side19405,Group252.side19405_sound⟩
def t19406 : Card gy true := ⟨Group252.side19406,Group252.side19406_sound⟩
def t19407 : Card gy true := ⟨Group253.side19407,Group253.side19407_sound⟩
def t19408 : Card gx false := ⟨Group253.side19408,Group253.side19408_sound⟩
def t19409 : Card gx false := ⟨Group253.side19409,Group253.side19409_sound⟩
def t19410 : Card gx false := ⟨Group253.side19410,Group253.side19410_sound⟩
def t19411 : Card gx false := ⟨Group253.side19411,Group253.side19411_sound⟩
def t19412 : Card gy true := ⟨Group253.side19412,Group253.side19412_sound⟩
def t19413 : Card gx false := ⟨Group253.side19413,Group253.side19413_sound⟩
def t19414 : Card gy true := ⟨Group253.side19414,Group253.side19414_sound⟩
def t19415 : Card gx false := ⟨Group253.side19415,Group253.side19415_sound⟩
def t19416 : Card gy true := ⟨Group253.side19416,Group253.side19416_sound⟩
def t19417 : Card gy true := ⟨Group253.side19417,Group253.side19417_sound⟩
def t19418 : Card gx false := ⟨Group253.side19418,Group253.side19418_sound⟩
def t19419 : Card gx false := ⟨Group253.side19419,Group253.side19419_sound⟩
def t19420 : Card gy true := ⟨Group253.side19420,Group253.side19420_sound⟩
def t19421 : Card gy true := ⟨Group253.side19421,Group253.side19421_sound⟩
def t19422 : Card gy true := ⟨Group253.side19422,Group253.side19422_sound⟩
def t19423 : Card gy true := ⟨Group253.side19423,Group253.side19423_sound⟩
def t19424 : Card gx false := ⟨Group253.side19424,Group253.side19424_sound⟩
def t19425 : Card gx false := ⟨Group253.side19425,Group253.side19425_sound⟩
def t19426 : Card gx false := ⟨Group253.side19426,Group253.side19426_sound⟩
def t19427 : Card gx false := ⟨Group253.side19427,Group253.side19427_sound⟩
def t19428 : Card gx false := ⟨Group253.side19428,Group253.side19428_sound⟩
def t19429 : Card gx false := ⟨Group253.side19429,Group253.side19429_sound⟩
def t19430 : Card gx false := ⟨Group253.side19430,Group253.side19430_sound⟩
def t19431 : Card gx false := ⟨Group253.side19431,Group253.side19431_sound⟩
def t19432 : Card gx false := ⟨Group253.side19432,Group253.side19432_sound⟩
def t19433 : Card gx false := ⟨Group253.side19433,Group253.side19433_sound⟩
def t19434 : Card gx false := ⟨Group253.side19434,Group253.side19434_sound⟩
def t19435 : Card gx false := ⟨Group253.side19435,Group253.side19435_sound⟩
def t19436 : Card gx false := ⟨Group253.side19436,Group253.side19436_sound⟩
def t19437 : Card gx false := ⟨Group253.side19437,Group253.side19437_sound⟩
def t19438 : Card gx false := ⟨Group253.side19438,Group253.side19438_sound⟩
def t19439 : Card gy true := ⟨Group253.side19439,Group253.side19439_sound⟩
def t19440 : Card gy true := ⟨Group253.side19440,Group253.side19440_sound⟩
def t19441 : Card gx false := ⟨Group253.side19441,Group253.side19441_sound⟩
def t19442 : Card gx false := ⟨Group253.side19442,Group253.side19442_sound⟩
def t19443 : Card gx false := ⟨Group253.side19443,Group253.side19443_sound⟩
def t19444 : Card gx false := ⟨Group253.side19444,Group253.side19444_sound⟩
def t19445 : Card gy true := ⟨Group253.side19445,Group253.side19445_sound⟩
def t19446 : Card gy true := ⟨Group253.side19446,Group253.side19446_sound⟩
def t19447 : Card gx false := ⟨Group253.side19447,Group253.side19447_sound⟩
def t19448 : Card gx false := ⟨Group253.side19448,Group253.side19448_sound⟩
def t19449 : Card gx false := ⟨Group253.side19449,Group253.side19449_sound⟩
def t19450 : Card gx false := ⟨Group253.side19450,Group253.side19450_sound⟩
def t19451 : Card gx false := ⟨Group253.side19451,Group253.side19451_sound⟩
def t19452 : Card gx false := ⟨Group253.side19452,Group253.side19452_sound⟩
def t19453 : Card gx false := ⟨Group253.side19453,Group253.side19453_sound⟩
def t19454 : Card gy true := ⟨Group253.side19454,Group253.side19454_sound⟩
def t19455 : Card gy true := ⟨Group253.side19455,Group253.side19455_sound⟩
def t19456 : Card gy true := ⟨Group253.side19456,Group253.side19456_sound⟩
def t19457 : Card gy true := ⟨Group253.side19457,Group253.side19457_sound⟩
def t19458 : Card gx false := ⟨Group253.side19458,Group253.side19458_sound⟩
def t19459 : Card gy true := ⟨Group253.side19459,Group253.side19459_sound⟩
def t19460 : Card gy true := ⟨Group253.side19460,Group253.side19460_sound⟩
def t19461 : Card gy true := ⟨Group253.side19461,Group253.side19461_sound⟩
def t19462 : Card gy true := ⟨Group253.side19462,Group253.side19462_sound⟩
def t19463 : Card gx false := ⟨Group253.side19463,Group253.side19463_sound⟩
def t19464 : Card gy true := ⟨Group253.side19464,Group253.side19464_sound⟩
def t19465 : Card gy true := ⟨Group253.side19465,Group253.side19465_sound⟩
def t19466 : Card gy true := ⟨Group253.side19466,Group253.side19466_sound⟩
def t19467 : Card gy true := ⟨Group253.side19467,Group253.side19467_sound⟩
def t19468 : Card gx false := ⟨Group253.side19468,Group253.side19468_sound⟩
def t19469 : Card gx false := ⟨Group253.side19469,Group253.side19469_sound⟩
def t19470 : Card gx false := ⟨Group253.side19470,Group253.side19470_sound⟩
def t19471 : Card gx false := ⟨Group253.side19471,Group253.side19471_sound⟩
def t19472 : Card gx false := ⟨Group253.side19472,Group253.side19472_sound⟩
def t19473 : Card gx false := ⟨Group253.side19473,Group253.side19473_sound⟩
def t19474 : Card gx false := ⟨Group253.side19474,Group253.side19474_sound⟩
def t19475 : Card gx false := ⟨Group253.side19475,Group253.side19475_sound⟩
def t19476 : Card gx false := ⟨Group254.side19476,Group254.side19476_sound⟩
def t19477 : Card gx false := ⟨Group254.side19477,Group254.side19477_sound⟩
def t19478 : Card gx false := ⟨Group254.side19478,Group254.side19478_sound⟩
def t19479 : Card gx false := ⟨Group254.side19479,Group254.side19479_sound⟩
def t19480 : Card gx false := ⟨Group254.side19480,Group254.side19480_sound⟩
def t19481 : Card gx false := ⟨Group254.side19481,Group254.side19481_sound⟩
def t19482 : Card gx false := ⟨Group254.side19482,Group254.side19482_sound⟩
def t19483 : Card gx false := ⟨Group254.side19483,Group254.side19483_sound⟩
def t19484 : Card gx false := ⟨Group254.side19484,Group254.side19484_sound⟩
def t19485 : Card gx false := ⟨Group254.side19485,Group254.side19485_sound⟩
def t19486 : Card gx false := ⟨Group254.side19486,Group254.side19486_sound⟩
def t19487 : Card gx false := ⟨Group254.side19487,Group254.side19487_sound⟩
def t19488 : Card gx false := ⟨Group254.side19488,Group254.side19488_sound⟩
def t19489 : Card gx false := ⟨Group254.side19489,Group254.side19489_sound⟩
def t19490 : Card gx false := ⟨Group254.side19490,Group254.side19490_sound⟩
def t19491 : Card gx false := ⟨Group254.side19491,Group254.side19491_sound⟩
def t19492 : Card gy true := ⟨Group254.side19492,Group254.side19492_sound⟩
def t19493 : Card gy true := ⟨Group254.side19493,Group254.side19493_sound⟩
def t19494 : Card gx false := ⟨Group254.side19494,Group254.side19494_sound⟩
def t19495 : Card gx false := ⟨Group254.side19495,Group254.side19495_sound⟩
def t19496 : Card gx false := ⟨Group254.side19496,Group254.side19496_sound⟩
def t19497 : Card gx false := ⟨Group254.side19497,Group254.side19497_sound⟩
def t19498 : Card gx false := ⟨Group254.side19498,Group254.side19498_sound⟩
def t19499 : Card gx false := ⟨Group254.side19499,Group254.side19499_sound⟩
def t19500 : Card gx false := ⟨Group254.side19500,Group254.side19500_sound⟩
def t19501 : Card gx false := ⟨Group254.side19501,Group254.side19501_sound⟩
def t19502 : Card gx false := ⟨Group254.side19502,Group254.side19502_sound⟩
def t19503 : Card gx false := ⟨Group254.side19503,Group254.side19503_sound⟩
def t19504 : Card gx false := ⟨Group254.side19504,Group254.side19504_sound⟩
def t19505 : Card gx false := ⟨Group254.side19505,Group254.side19505_sound⟩
def t19506 : Card gx false := ⟨Group254.side19506,Group254.side19506_sound⟩
def t19507 : Card gy true := ⟨Group254.side19507,Group254.side19507_sound⟩
def t19508 : Card gy true := ⟨Group254.side19508,Group254.side19508_sound⟩
def t19509 : Card gx false := ⟨Group254.side19509,Group254.side19509_sound⟩
def t19510 : Card gx false := ⟨Group254.side19510,Group254.side19510_sound⟩
def t19511 : Card gx false := ⟨Group254.side19511,Group254.side19511_sound⟩
def t19512 : Card gx false := ⟨Group254.side19512,Group254.side19512_sound⟩
def t19513 : Card gx false := ⟨Group254.side19513,Group254.side19513_sound⟩
def t19514 : Card gx false := ⟨Group254.side19514,Group254.side19514_sound⟩
def t19515 : Card gx false := ⟨Group254.side19515,Group254.side19515_sound⟩
def t19516 : Card gx false := ⟨Group254.side19516,Group254.side19516_sound⟩
def t19517 : Card gx false := ⟨Group254.side19517,Group254.side19517_sound⟩
def t19518 : Card gx false := ⟨Group254.side19518,Group254.side19518_sound⟩
def t19519 : Card gx false := ⟨Group254.side19519,Group254.side19519_sound⟩
def t19520 : Card gx false := ⟨Group254.side19520,Group254.side19520_sound⟩
def t19521 : Card gx false := ⟨Group254.side19521,Group254.side19521_sound⟩
def t19522 : Card gy true := ⟨Group254.side19522,Group254.side19522_sound⟩
def t19523 : Card gy true := ⟨Group254.side19523,Group254.side19523_sound⟩
def t19524 : Card gx false := ⟨Group254.side19524,Group254.side19524_sound⟩
def t19525 : Card gx false := ⟨Group254.side19525,Group254.side19525_sound⟩
def t19526 : Card gx false := ⟨Group254.side19526,Group254.side19526_sound⟩
def t19527 : Card gx false := ⟨Group254.side19527,Group254.side19527_sound⟩
def t19528 : Card gx false := ⟨Group254.side19528,Group254.side19528_sound⟩
def t19529 : Card gx false := ⟨Group254.side19529,Group254.side19529_sound⟩
def t19530 : Card gy true := ⟨Group254.side19530,Group254.side19530_sound⟩
def t19531 : Card gy true := ⟨Group254.side19531,Group254.side19531_sound⟩
def t19532 : Card gx false := ⟨Group254.side19532,Group254.side19532_sound⟩
def t19533 : Card gx false := ⟨Group254.side19533,Group254.side19533_sound⟩
def t19534 : Card gx false := ⟨Group254.side19534,Group254.side19534_sound⟩
def t19535 : Card gy true := ⟨Group254.side19535,Group254.side19535_sound⟩
def t19536 : Card gy true := ⟨Group254.side19536,Group254.side19536_sound⟩
def t19537 : Card gy true := ⟨Group254.side19537,Group254.side19537_sound⟩
def t19538 : Card gy true := ⟨Group254.side19538,Group254.side19538_sound⟩
def t19539 : Card gx false := ⟨Group254.side19539,Group254.side19539_sound⟩
def t19540 : Card gy true := ⟨Group254.side19540,Group254.side19540_sound⟩
def t19541 : Card gy true := ⟨Group254.side19541,Group254.side19541_sound⟩
def t19542 : Card gx false := ⟨Group254.side19542,Group254.side19542_sound⟩
def t19543 : Card gx false := ⟨Group254.side19543,Group254.side19543_sound⟩
def t19544 : Card gx false := ⟨Group254.side19544,Group254.side19544_sound⟩
def t19545 : Card gx false := ⟨Group254.side19545,Group254.side19545_sound⟩
def t19546 : Card gx false := ⟨Group254.side19546,Group254.side19546_sound⟩
def t19547 : Card gx false := ⟨Group255.side19547,Group255.side19547_sound⟩
def t19548 : Card gx false := ⟨Group255.side19548,Group255.side19548_sound⟩
def t19549 : Card gx false := ⟨Group255.side19549,Group255.side19549_sound⟩
def t19550 : Card gx false := ⟨Group255.side19550,Group255.side19550_sound⟩
def t19551 : Card gx false := ⟨Group255.side19551,Group255.side19551_sound⟩
def t19552 : Card gy true := ⟨Group255.side19552,Group255.side19552_sound⟩
def t19553 : Card gy true := ⟨Group255.side19553,Group255.side19553_sound⟩
def t19554 : Card gy true := ⟨Group255.side19554,Group255.side19554_sound⟩
def t19555 : Card gy true := ⟨Group255.side19555,Group255.side19555_sound⟩
def t19556 : Card gx false := ⟨Group255.side19556,Group255.side19556_sound⟩
def t19557 : Card gx false := ⟨Group255.side19557,Group255.side19557_sound⟩
def t19558 : Card gy true := ⟨Group255.side19558,Group255.side19558_sound⟩
def t19559 : Card gy true := ⟨Group255.side19559,Group255.side19559_sound⟩
def t19560 : Card gx false := ⟨Group255.side19560,Group255.side19560_sound⟩
def t19561 : Card gy true := ⟨Group255.side19561,Group255.side19561_sound⟩
def t19562 : Card gy true := ⟨Group255.side19562,Group255.side19562_sound⟩
def t19563 : Card gy true := ⟨Group255.side19563,Group255.side19563_sound⟩
def t19564 : Card gy true := ⟨Group255.side19564,Group255.side19564_sound⟩
def t19565 : Card gy true := ⟨Group255.side19565,Group255.side19565_sound⟩
def t19566 : Card gy true := ⟨Group255.side19566,Group255.side19566_sound⟩
def t19567 : Card gy true := ⟨Group255.side19567,Group255.side19567_sound⟩
def t19568 : Card gy true := ⟨Group255.side19568,Group255.side19568_sound⟩
def t19569 : Card gy true := ⟨Group255.side19569,Group255.side19569_sound⟩
def t19570 : Card gy true := ⟨Group255.side19570,Group255.side19570_sound⟩
def t19571 : Card gy true := ⟨Group255.side19571,Group255.side19571_sound⟩
def t19572 : Card gy true := ⟨Group255.side19572,Group255.side19572_sound⟩
def t19573 : Card gy true := ⟨Group255.side19573,Group255.side19573_sound⟩
def t19574 : Card gy true := ⟨Group255.side19574,Group255.side19574_sound⟩
def t19575 : Card gy true := ⟨Group255.side19575,Group255.side19575_sound⟩
def t19576 : Card gy true := ⟨Group255.side19576,Group255.side19576_sound⟩
def t19577 : Card gx false := ⟨Group255.side19577,Group255.side19577_sound⟩
def t19578 : Card gx false := ⟨Group255.side19578,Group255.side19578_sound⟩
def t19579 : Card gx false := ⟨Group255.side19579,Group255.side19579_sound⟩
def t19580 : Card gx false := ⟨Group255.side19580,Group255.side19580_sound⟩
def t19581 : Card gx false := ⟨Group255.side19581,Group255.side19581_sound⟩
def t19582 : Card gx false := ⟨Group255.side19582,Group255.side19582_sound⟩
def t19583 : Card gx false := ⟨Group255.side19583,Group255.side19583_sound⟩
def t19584 : Card gx false := ⟨Group255.side19584,Group255.side19584_sound⟩
def t19585 : Card gx false := ⟨Group255.side19585,Group255.side19585_sound⟩
def t19586 : Card gx false := ⟨Group255.side19586,Group255.side19586_sound⟩
def t19587 : Card gx false := ⟨Group255.side19587,Group255.side19587_sound⟩
def t19588 : Card gx false := ⟨Group255.side19588,Group255.side19588_sound⟩
def t19589 : Card gy true := ⟨Group255.side19589,Group255.side19589_sound⟩
def t19590 : Card gy true := ⟨Group255.side19590,Group255.side19590_sound⟩
def t19591 : Card gy true := ⟨Group255.side19591,Group255.side19591_sound⟩
def t19592 : Card gy true := ⟨Group255.side19592,Group255.side19592_sound⟩
def t19593 : Card gy true := ⟨Group255.side19593,Group255.side19593_sound⟩
def t19594 : Card gy true := ⟨Group255.side19594,Group255.side19594_sound⟩
def t19595 : Card gx false := ⟨Group255.side19595,Group255.side19595_sound⟩
def t19596 : Card gx false := ⟨Group255.side19596,Group255.side19596_sound⟩
def t19597 : Card gy true := ⟨Group255.side19597,Group255.side19597_sound⟩
def t19598 : Card gy true := ⟨Group255.side19598,Group255.side19598_sound⟩
def t19599 : Card gy true := ⟨Group255.side19599,Group255.side19599_sound⟩
def t19600 : Card gy true := ⟨Group255.side19600,Group255.side19600_sound⟩
def t19601 : Card gx false := ⟨Group255.side19601,Group255.side19601_sound⟩
def t19602 : Card gx false := ⟨Group255.side19602,Group255.side19602_sound⟩
def t19603 : Card gx false := ⟨Group255.side19603,Group255.side19603_sound⟩
def t19604 : Card gx false := ⟨Group255.side19604,Group255.side19604_sound⟩
def t19605 : Card gx false := ⟨Group255.side19605,Group255.side19605_sound⟩
def t19606 : Card gx false := ⟨Group255.side19606,Group255.side19606_sound⟩
def t19607 : Card gx false := ⟨Group255.side19607,Group255.side19607_sound⟩
def t19608 : Card gx false := ⟨Group255.side19608,Group255.side19608_sound⟩
def t19609 : Card gx false := ⟨Group255.side19609,Group255.side19609_sound⟩
def t19610 : Card gx false := ⟨Group255.side19610,Group255.side19610_sound⟩
def t19611 : Card gx false := ⟨Group255.side19611,Group255.side19611_sound⟩
def t19612 : Card gx false := ⟨Group255.side19612,Group255.side19612_sound⟩
def t19613 : Card gx false := ⟨Group255.side19613,Group255.side19613_sound⟩
def t19614 : Card gx false := ⟨Group255.side19614,Group255.side19614_sound⟩
def t19615 : Card gx false := ⟨Group255.side19615,Group255.side19615_sound⟩
def t19616 : Card gx false := ⟨Group255.side19616,Group255.side19616_sound⟩
def t19617 : Card gx false := ⟨Group255.side19617,Group255.side19617_sound⟩
def t19618 : Card gx false := ⟨Group255.side19618,Group255.side19618_sound⟩
def t19619 : Card gx false := ⟨Group255.side19619,Group255.side19619_sound⟩
def t19620 : Card gx false := ⟨Group255.side19620,Group255.side19620_sound⟩
def t19621 : Card gx false := ⟨Group255.side19621,Group255.side19621_sound⟩
def t19622 : Card gx false := ⟨Group255.side19622,Group255.side19622_sound⟩
def t19623 : Card gx false := ⟨Group255.side19623,Group255.side19623_sound⟩
def t19624 : Card gx false := ⟨Group255.side19624,Group255.side19624_sound⟩
def t19625 : Card gx false := ⟨Group255.side19625,Group255.side19625_sound⟩
def t19626 : Card gx false := ⟨Group255.side19626,Group255.side19626_sound⟩
def t19627 : Card gx false := ⟨Group255.side19627,Group255.side19627_sound⟩
def t19628 : Card gx false := ⟨Group255.side19628,Group255.side19628_sound⟩
def t19629 : Card gx false := ⟨Group255.side19629,Group255.side19629_sound⟩
def t19630 : Card gx false := ⟨Group255.side19630,Group255.side19630_sound⟩
def t19631 : Card gx false := ⟨Group255.side19631,Group255.side19631_sound⟩
def t19632 : Card gx false := ⟨Group255.side19632,Group255.side19632_sound⟩
def t19633 : Card gx false := ⟨Group255.side19633,Group255.side19633_sound⟩
def t19634 : Card gx false := ⟨Group255.side19634,Group255.side19634_sound⟩
def t19635 : Card gx false := ⟨Group255.side19635,Group255.side19635_sound⟩
def t19636 : Card gx false := ⟨Group255.side19636,Group255.side19636_sound⟩
def t19637 : Card gx false := ⟨Group255.side19637,Group255.side19637_sound⟩
def t19638 : Card gy true := ⟨Group255.side19638,Group255.side19638_sound⟩
def t19639 : Card gx false := ⟨Group255.side19639,Group255.side19639_sound⟩
def t19640 : Card gx false := ⟨Group255.side19640,Group255.side19640_sound⟩
def t19641 : Card gx false := ⟨Group255.side19641,Group255.side19641_sound⟩
def t19642 : Card gx false := ⟨Group255.side19642,Group255.side19642_sound⟩
def t19643 : Card gx false := ⟨Group255.side19643,Group255.side19643_sound⟩
def t19644 : Card gx false := ⟨Group255.side19644,Group255.side19644_sound⟩
def t19645 : Card gx false := ⟨Group255.side19645,Group255.side19645_sound⟩
def t19646 : Card gx false := ⟨Group255.side19646,Group255.side19646_sound⟩
def t19647 : Card gx false := ⟨Group255.side19647,Group255.side19647_sound⟩
def t19648 : Card gx false := ⟨Group255.side19648,Group255.side19648_sound⟩
def t19649 : Card gx false := ⟨Group255.side19649,Group255.side19649_sound⟩
def t19650 : Card gx false := ⟨Group255.side19650,Group255.side19650_sound⟩
def t19651 : Card gx false := ⟨Group255.side19651,Group255.side19651_sound⟩
def t19652 : Card gy true := ⟨Group255.side19652,Group255.side19652_sound⟩
def t19653 : Card gx false := ⟨Group255.side19653,Group255.side19653_sound⟩
def t19654 : Card gy true := ⟨Group255.side19654,Group255.side19654_sound⟩
def t19655 : Card gy true := ⟨Group255.side19655,Group255.side19655_sound⟩
def t19656 : Card gx false := ⟨Group255.side19656,Group255.side19656_sound⟩
def t19657 : Card gx false := ⟨Group255.side19657,Group255.side19657_sound⟩
def t19658 : Card gx false := ⟨Group255.side19658,Group255.side19658_sound⟩
def t19659 : Card gx false := ⟨Group255.side19659,Group255.side19659_sound⟩
def t19660 : Card gx false := ⟨Group255.side19660,Group255.side19660_sound⟩
def t19661 : Card gx false := ⟨Group255.side19661,Group255.side19661_sound⟩
def t19662 : Card gx false := ⟨Group255.side19662,Group255.side19662_sound⟩
def t19663 : Card gx false := ⟨Group255.side19663,Group255.side19663_sound⟩
def t19664 : Card gy true := ⟨Group255.side19664,Group255.side19664_sound⟩
def t19665 : Card gx false := ⟨Group256.side19665,Group256.side19665_sound⟩
def t19666 : Card gx false := ⟨Group256.side19666,Group256.side19666_sound⟩
def t19667 : Card gx false := ⟨Group256.side19667,Group256.side19667_sound⟩
def t19668 : Card gx false := ⟨Group256.side19668,Group256.side19668_sound⟩
def t19669 : Card gx false := ⟨Group256.side19669,Group256.side19669_sound⟩
def t19670 : Card gx false := ⟨Group256.side19670,Group256.side19670_sound⟩
def t19671 : Card gy true := ⟨Group256.side19671,Group256.side19671_sound⟩
def t19672 : Card gy true := ⟨Group256.side19672,Group256.side19672_sound⟩
def t19673 : Card gx false := ⟨Group256.side19673,Group256.side19673_sound⟩
def t19674 : Card gx false := ⟨Group256.side19674,Group256.side19674_sound⟩
def t19675 : Card gx false := ⟨Group256.side19675,Group256.side19675_sound⟩
def t19676 : Card gx false := ⟨Group256.side19676,Group256.side19676_sound⟩
def t19677 : Card gx false := ⟨Group256.side19677,Group256.side19677_sound⟩
def t19678 : Card gx false := ⟨Group256.side19678,Group256.side19678_sound⟩
def t19679 : Card gx false := ⟨Group256.side19679,Group256.side19679_sound⟩
def t19680 : Card gx false := ⟨Group256.side19680,Group256.side19680_sound⟩
def t19681 : Card gx false := ⟨Group256.side19681,Group256.side19681_sound⟩
def t19682 : Card gx false := ⟨Group256.side19682,Group256.side19682_sound⟩
def t19683 : Card gx false := ⟨Group256.side19683,Group256.side19683_sound⟩
def t19684 : Card gx false := ⟨Group256.side19684,Group256.side19684_sound⟩
def t19685 : Card gx false := ⟨Group256.side19685,Group256.side19685_sound⟩
def t19686 : Card gx false := ⟨Group256.side19686,Group256.side19686_sound⟩
def t19687 : Card gx false := ⟨Group256.side19687,Group256.side19687_sound⟩
def t19688 : Card gx false := ⟨Group256.side19688,Group256.side19688_sound⟩
def t19689 : Card gx false := ⟨Group256.side19689,Group256.side19689_sound⟩
def t19690 : Card gx false := ⟨Group256.side19690,Group256.side19690_sound⟩
def t19691 : Card gx false := ⟨Group256.side19691,Group256.side19691_sound⟩
def t19692 : Card gx false := ⟨Group256.side19692,Group256.side19692_sound⟩
def t19693 : Card gx false := ⟨Group256.side19693,Group256.side19693_sound⟩
def t19694 : Card gx false := ⟨Group256.side19694,Group256.side19694_sound⟩
def t19695 : Card gx false := ⟨Group256.side19695,Group256.side19695_sound⟩
def t19696 : Card gx false := ⟨Group256.side19696,Group256.side19696_sound⟩
def t19697 : Card gy true := ⟨Group256.side19697,Group256.side19697_sound⟩
def t19698 : Card gy true := ⟨Group256.side19698,Group256.side19698_sound⟩
def t19699 : Card gy true := ⟨Group256.side19699,Group256.side19699_sound⟩
def t19700 : Card gx false := ⟨Group256.side19700,Group256.side19700_sound⟩
def t19701 : Card gx false := ⟨Group256.side19701,Group256.side19701_sound⟩
def t19702 : Card gy true := ⟨Group256.side19702,Group256.side19702_sound⟩
def t19703 : Card gy true := ⟨Group256.side19703,Group256.side19703_sound⟩
def t19704 : Card gx false := ⟨Group256.side19704,Group256.side19704_sound⟩
def t19705 : Card gx false := ⟨Group256.side19705,Group256.side19705_sound⟩
def t19706 : Card gy true := ⟨Group256.side19706,Group256.side19706_sound⟩
def t19707 : Card gy true := ⟨Group256.side19707,Group256.side19707_sound⟩
def t19708 : Card gy true := ⟨Group256.side19708,Group256.side19708_sound⟩
def t19709 : Card gy true := ⟨Group256.side19709,Group256.side19709_sound⟩
def t19710 : Card gy true := ⟨Group256.side19710,Group256.side19710_sound⟩
def t19711 : Card gy true := ⟨Group256.side19711,Group256.side19711_sound⟩
def t19712 : Card gx false := ⟨Group256.side19712,Group256.side19712_sound⟩
def t19713 : Card gx false := ⟨Group256.side19713,Group256.side19713_sound⟩
def t19714 : Card gx false := ⟨Group256.side19714,Group256.side19714_sound⟩
def t19715 : Card gx false := ⟨Group256.side19715,Group256.side19715_sound⟩
def t19716 : Card gx false := ⟨Group256.side19716,Group256.side19716_sound⟩
def t19717 : Card gx false := ⟨Group256.side19717,Group256.side19717_sound⟩
def t19718 : Card gx false := ⟨Group256.side19718,Group256.side19718_sound⟩
def t19719 : Card gx false := ⟨Group256.side19719,Group256.side19719_sound⟩
def t19720 : Card gx false := ⟨Group256.side19720,Group256.side19720_sound⟩
def t19721 : Card gx false := ⟨Group256.side19721,Group256.side19721_sound⟩
def t19722 : Card gx false := ⟨Group256.side19722,Group256.side19722_sound⟩
def t19723 : Card gx false := ⟨Group256.side19723,Group256.side19723_sound⟩
def t19724 : Card gx false := ⟨Group256.side19724,Group256.side19724_sound⟩
def t19725 : Card gx false := ⟨Group256.side19725,Group256.side19725_sound⟩
def t19726 : Card gx false := ⟨Group256.side19726,Group256.side19726_sound⟩
def t19727 : Card gx false := ⟨Group256.side19727,Group256.side19727_sound⟩
def t19728 : Card gx false := ⟨Group256.side19728,Group256.side19728_sound⟩
def t19729 : Card gy true := ⟨Group256.side19729,Group256.side19729_sound⟩
def t19730 : Card gx false := ⟨Group256.side19730,Group256.side19730_sound⟩
def t19731 : Card gy true := ⟨Group256.side19731,Group256.side19731_sound⟩
def t19732 : Card gx false := ⟨Group256.side19732,Group256.side19732_sound⟩
def t19733 : Card gx false := ⟨Group256.side19733,Group256.side19733_sound⟩
def t19734 : Card gx false := ⟨Group256.side19734,Group256.side19734_sound⟩
def t19735 : Card gy true := ⟨Group256.side19735,Group256.side19735_sound⟩
def t19736 : Card gy true := ⟨Group256.side19736,Group256.side19736_sound⟩
def t19737 : Card gy true := ⟨Group256.side19737,Group256.side19737_sound⟩
def t19738 : Card gy true := ⟨Group256.side19738,Group256.side19738_sound⟩
def t19739 : Card gy true := ⟨Group256.side19739,Group256.side19739_sound⟩
def t19740 : Card gy true := ⟨Group256.side19740,Group256.side19740_sound⟩
def t19741 : Card gx false := ⟨Group256.side19741,Group256.side19741_sound⟩
def t19742 : Card gx false := ⟨Group256.side19742,Group256.side19742_sound⟩
def t19743 : Card gy true := ⟨Group256.side19743,Group256.side19743_sound⟩
def t19744 : Card gy true := ⟨Group256.side19744,Group256.side19744_sound⟩
def t19745 : Card gx false := ⟨Group256.side19745,Group256.side19745_sound⟩
def t19746 : Card gx false := ⟨Group256.side19746,Group256.side19746_sound⟩
def t19747 : Card gx false := ⟨Group256.side19747,Group256.side19747_sound⟩
def t19748 : Card gx false := ⟨Group256.side19748,Group256.side19748_sound⟩
def t19749 : Card gx false := ⟨Group256.side19749,Group256.side19749_sound⟩
def t19750 : Card gy true := ⟨Group256.side19750,Group256.side19750_sound⟩
def t19751 : Card gy true := ⟨Group256.side19751,Group256.side19751_sound⟩
def t19752 : Card gy true := ⟨Group256.side19752,Group256.side19752_sound⟩
def t19753 : Card gy true := ⟨Group256.side19753,Group256.side19753_sound⟩
def t19754 : Card gx false := ⟨Group257.side19754,Group257.side19754_sound⟩
def t19755 : Card gx false := ⟨Group257.side19755,Group257.side19755_sound⟩
def t19756 : Card gx false := ⟨Group257.side19756,Group257.side19756_sound⟩
def t19757 : Card gy true := ⟨Group257.side19757,Group257.side19757_sound⟩
def t19758 : Card gy true := ⟨Group257.side19758,Group257.side19758_sound⟩
def t19759 : Card gx false := ⟨Group257.side19759,Group257.side19759_sound⟩
def t19760 : Card gx false := ⟨Group257.side19760,Group257.side19760_sound⟩
def t19761 : Card gx false := ⟨Group257.side19761,Group257.side19761_sound⟩
def t19762 : Card gx false := ⟨Group257.side19762,Group257.side19762_sound⟩
def t19763 : Card gx false := ⟨Group257.side19763,Group257.side19763_sound⟩
def t19764 : Card gx false := ⟨Group257.side19764,Group257.side19764_sound⟩
def t19765 : Card gx false := ⟨Group257.side19765,Group257.side19765_sound⟩
def t19766 : Card gx false := ⟨Group257.side19766,Group257.side19766_sound⟩
def t19767 : Card gy true := ⟨Group257.side19767,Group257.side19767_sound⟩
def t19768 : Card gy true := ⟨Group257.side19768,Group257.side19768_sound⟩
def t19769 : Card gx false := ⟨Group257.side19769,Group257.side19769_sound⟩
def t19770 : Card gx false := ⟨Group257.side19770,Group257.side19770_sound⟩
def t19771 : Card gx false := ⟨Group257.side19771,Group257.side19771_sound⟩
def t19772 : Card gx false := ⟨Group257.side19772,Group257.side19772_sound⟩
def t19773 : Card gx false := ⟨Group257.side19773,Group257.side19773_sound⟩
def t19774 : Card gx false := ⟨Group257.side19774,Group257.side19774_sound⟩
def t19775 : Card gx false := ⟨Group257.side19775,Group257.side19775_sound⟩
def t19776 : Card gx false := ⟨Group257.side19776,Group257.side19776_sound⟩
def t19777 : Card gy true := ⟨Group257.side19777,Group257.side19777_sound⟩
def t19778 : Card gy true := ⟨Group257.side19778,Group257.side19778_sound⟩
def t19779 : Card gx false := ⟨Group257.side19779,Group257.side19779_sound⟩
def t19780 : Card gx false := ⟨Group257.side19780,Group257.side19780_sound⟩
def t19781 : Card gy true := ⟨Group257.side19781,Group257.side19781_sound⟩
def t19782 : Card gy true := ⟨Group257.side19782,Group257.side19782_sound⟩
def t19783 : Card gx false := ⟨Group257.side19783,Group257.side19783_sound⟩
def t19784 : Card gx false := ⟨Group257.side19784,Group257.side19784_sound⟩
def t19785 : Card gx false := ⟨Group257.side19785,Group257.side19785_sound⟩
def t19786 : Card gx false := ⟨Group257.side19786,Group257.side19786_sound⟩
def t19787 : Card gy true := ⟨Group257.side19787,Group257.side19787_sound⟩
def t19788 : Card gy true := ⟨Group257.side19788,Group257.side19788_sound⟩
def t19789 : Card gx false := ⟨Group257.side19789,Group257.side19789_sound⟩
def t19790 : Card gx false := ⟨Group257.side19790,Group257.side19790_sound⟩
def t19791 : Card gx false := ⟨Group257.side19791,Group257.side19791_sound⟩
def t19792 : Card gx false := ⟨Group257.side19792,Group257.side19792_sound⟩
def t19793 : Card gx false := ⟨Group257.side19793,Group257.side19793_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 343000000000000000000000000
(.left false 250000000000000000000000000
(.stop 95 t19150 t19151)
(.right false 171500000000000000000000000
(.stop 63 t19152 t19153)
(.left false 375000000000000000000000000
(.stop 63 t19154 t19155)
(.stop 63 t19156 t19155))))
(.left false 250000000000000000000000000
(.right false 514500000000000000000000000
(.stop 63 t19150 t19157)
(.stop 63 t19150 t19158))
(.right false 514500000000000000000000000
(.left false 375000000000000000000000000
(.stop 63 t19154 t19157)
(.right true 105000000000000000000000000
(.stop 63 t19156 t19160)
(.stop 63 t19156 t19159)))
(.left false 375000000000000000000000000
(.stop 63 t19154 t19158)
(.right true 105000000000000000000000000
(.stop 63 t19156 t19162)
(.stop 63 t19156 t19161))))))
(.right false 343000000000000000000000000
(.left false 750000000000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t19163 t19153)
(.right false 257250000000000000000000000
(.stop 63 t19163 t19164)
(.stop 63 t19163 t19165)))
(.right false 171500000000000000000000000
(.stop 63 t19166 t19153)
(.right false 257250000000000000000000000
(.stop 63 t19166 t19164)
(.stop 63 t19166 t19165))))
(.left false 750000000000000000000000000
(.right false 514500000000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t19163 t19160)
(.left true 105000000000000000000000000
(.stop 63 t19168 t19159)
(.stop 95 t19167 t19159)))
(.right true 105000000000000000000000000
(.stop 95 t19163 t19162)
(.left true 105000000000000000000000000
(.stop 63 t19168 t19161)
(.stop 95 t19167 t19161))))
(.right false 514500000000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t19166 t19160)
(.left true 105000000000000000000000000
(.stop 63 t19170 t19159)
(.stop 95 t19169 t19159)))
(.right true 105000000000000000000000000
(.stop 95 t19166 t19162)
(.left true 105000000000000000000000000
(.stop 63 t19170 t19161)
(.stop 95 t19169 t19161)))))))

theorem tree11_ok : Route.test 92 359 60478495700374 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 343000000000000000000000000
(.left false 250000000000000000000000000
(.right false 171500000000000000000000000
(.right false 85750000000000000000000000
(.stop 63 t19150 t19171)
(.stop 63 t19150 t19172))
(.right false 257250000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t19173 t19174)
(.stop 95 t19175 t19174))
(.left false 125000000000000000000000000
(.stop 95 t19173 t19176)
(.stop 95 t19175 t19176))))
(.right false 171500000000000000000000000
(.left false 375000000000000000000000000
(.right false 85750000000000000000000000
(.stop 63 t19154 t19171)
(.stop 95 t19154 t19172))
(.right false 85750000000000000000000000
(.stop 63 t19156 t19171)
(.stop 95 t19156 t19172)))
(.right false 257250000000000000000000000
(.left false 375000000000000000000000000
(.stop 95 t19154 t19174)
(.right false 214375000000000000000000000
(.stop 95 t19156 t19177)
(.stop 95 t19156 t19178)))
(.left false 375000000000000000000000000
(.left true 105000000000000000000000000
(.stop 95 t19180 t19176)
(.stop 95 t19179 t19176))
(.left true 105000000000000000000000000
(.stop 95 t19182 t19176)
(.stop 127 t19181 t19176))))))
(.right false 514500000000000000000000000
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t19173 t19183)
(.stop 95 t19173 t19184))
(.right false 428750000000000000000000000
(.stop 95 t19175 t19183)
(.stop 95 t19175 t19184)))
(.left false 375000000000000000000000000
(.right false 428750000000000000000000000
(.left true 105000000000000000000000000
(.stop 95 t19180 t19183)
(.stop 127 t19179 t19183))
(.left true 105000000000000000000000000
(.stop 95 t19180 t19184)
(.stop 127 t19179 t19184)))
(.right false 428750000000000000000000000
(.left true 105000000000000000000000000
(.stop 95 t19182 t19183)
(.right true 163750000000000000000000000
(.stop 63 t19181 t19185)
(.stop 95 t19181 t19186)))
(.left true 105000000000000000000000000
(.stop 95 t19182 t19184)
(.right true 163750000000000000000000000
(.stop 63 t19181 t19187)
(.stop 127 t19181 t19188))))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.stop 95 t19173 t19189)
(.left false 187500000000000000000000000
(.stop 95 t19190 t19189)
(.stop 127 t19191 t19189)))
(.left false 375000000000000000000000000
(.left true 105000000000000000000000000
(.right false 600250000000000000000000000
(.stop 95 t19180 t19194)
(.stop 95 t19180 t19195))
(.left false 312500000000000000000000000
(.stop 127 t19192 t19189)
(.right false 600250000000000000000000000
(.stop 95 t19193 t19194)
(.stop 95 t19193 t19195))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.stop 95 t19197 t19189)
(.stop 127 t19196 t19189))
(.right false 600250000000000000000000000
(.stop 127 t19181 t19194)
(.stop 127 t19181 t19195)))))))
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 750000000000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t19163 t19171)
(.left false 625000000000000000000000000
(.stop 95 t19198 t19172)
(.stop 95 t19199 t19172)))
(.right false 85750000000000000000000000
(.stop 95 t19166 t19171)
(.left true 105000000000000000000000000
(.stop 95 t19170 t19172)
(.right false 128625000000000000000000000
(.stop 95 t19169 t19200)
(.stop 95 t19169 t19201)))))
(.left false 750000000000000000000000000
(.right false 257250000000000000000000000
(.left true 105000000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t19204 t19174)
(.stop 95 t19205 t19174))
(.right false 214375000000000000000000000
(.stop 127 t19167 t19177)
(.left false 625000000000000000000000000
(.stop 95 t19202 t19178)
(.stop 95 t19203 t19178))))
(.left true 105000000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t19204 t19176)
(.stop 95 t19205 t19176))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t19202 t19206)
(.stop 95 t19202 t19207))
(.right true 163750000000000000000000000
(.stop 63 t19203 t19206)
(.stop 95 t19203 t19207)))))
(.right false 257250000000000000000000000
(.left true 105000000000000000000000000
(.right false 214375000000000000000000000
(.stop 95 t19170 t19177)
(.stop 95 t19170 t19178))
(.right false 214375000000000000000000000
(.stop 127 t19169 t19177)
(.right true 163750000000000000000000000
(.stop 63 t19169 t19208)
(.stop 95 t19169 t19209))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.stop 95 t19213 t19176)
(.stop 127 t19212 t19176))
(.right true 163750000000000000000000000
(.stop 63 t19169 t19206)
(.right false 300125000000000000000000000
(.stop 127 t19169 t19210)
(.stop 127 t19169 t19211)))))))
(.right false 514500000000000000000000000
(.left false 750000000000000000000000000
(.right false 428750000000000000000000000
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.stop 95 t19215 t19183)
(.stop 127 t19214 t19183))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t19202 t19185)
(.stop 127 t19202 t19186))
(.right true 163750000000000000000000000
(.stop 63 t19203 t19185)
(.stop 127 t19203 t19186))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.stop 95 t19215 t19184)
(.stop 127 t19214 t19184))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t19202 t19187)
(.stop 127 t19202 t19188))
(.right true 163750000000000000000000000
(.stop 63 t19203 t19187)
(.stop 127 t19203 t19188)))))
(.right false 428750000000000000000000000
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.stop 95 t19213 t19183)
(.stop 127 t19212 t19183))
(.right true 163750000000000000000000000
(.stop 95 t19169 t19185)
(.left false 875000000000000000000000000
(.stop 127 t19216 t19186)
(.stop 127 t19217 t19186))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.stop 95 t19213 t19184)
(.stop 127 t19212 t19184))
(.right true 163750000000000000000000000
(.stop 95 t19169 t19187)
(.left true 131250000000000000000000000
(.stop 159 t19220 t19188)
(.left false 875000000000000000000000000
(.stop 127 t19218 t19188)
(.stop 127 t19219 t19188)))))))
(.left false 750000000000000000000000000
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.stop 127 t19215 t19189)
(.left false 625000000000000000000000000
(.stop 127 t19227 t19189)
(.stop 127 t19228 t19189)))
(.left false 625000000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t19202 t19221)
(.stop 127 t19202 t19222))
(.left true 131250000000000000000000000
(.stop 127 t19224 t19195)
(.stop 127 t19223 t19195)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19203 t19221)
(.stop 127 t19203 t19222))
(.left true 131250000000000000000000000
(.stop 127 t19226 t19195)
(.stop 127 t19225 t19195)))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.stop 127 t19213 t19189)
(.right false 600250000000000000000000000
(.stop 127 t19212 t19194)
(.stop 127 t19212 t19195)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19169 t19221)
(.left true 131250000000000000000000000
(.stop 159 t19220 t19222)
(.stop 159 t19229 t19222)))
(.left true 131250000000000000000000000
(.stop 159 t19220 t19195)
(.right true 163750000000000000000000000
(.stop 95 t19229 t19230)
(.stop 127 t19229 t19231)))))))))

theorem tree10_ok : Route.test 92 359 60478495700374 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1355000000000000000000000000
(.left false 250000000000000000000000000
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.left false 125000000000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t19232 t19153)
(.left true 215937500000000000000000000
(.stop 63 t19233 t19155)
(.stop 63 t19234 t19155)))
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.stop 47 t19235 t19153)
(.stop 63 t19236 t19153))
(.left true 215937500000000000000000000
(.stop 63 t19235 t19155)
(.left true 310859375000000000000000000
(.stop 63 t19237 t19155)
(.stop 63 t19238 t19155)))))
(.left false 125000000000000000000000000
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t19233 t19157)
(.stop 95 t19234 t19157))
(.left true 215937500000000000000000000
(.stop 63 t19233 t19158)
(.left true 310859375000000000000000000
(.stop 63 t19239 t19158)
(.stop 63 t19240 t19158))))
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t19235 t19157)
(.left true 310859375000000000000000000
(.stop 63 t19237 t19157)
(.stop 63 t19238 t19157)))
(.left true 215937500000000000000000000
(.stop 63 t19235 t19158)
(.left true 310859375000000000000000000
(.stop 63 t19237 t19158)
(.stop 63 t19238 t19158))))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t19241 t19151)
(.left true 614609375000000000000000000
(.stop 63 t19242 t19151)
(.stop 47 t19243 t19151)))
(.left false 125000000000000000000000000
(.right false 514500000000000000000000000
(.stop 63 t19241 t19157)
(.stop 63 t19241 t19158))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t19242 t19157)
(.stop 47 t19243 t19157))
(.left true 614609375000000000000000000
(.stop 63 t19242 t19158)
(.stop 47 t19243 t19158)))))
(.right false 343000000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t19244 t19151)
(.stop 63 t19245 t19151))
(.left false 125000000000000000000000000
(.left true 1070234375000000000000000000
(.stop 47 t19246 t19247)
(.stop 31 t19248 t19247))
(.left true 1070234375000000000000000000
(.stop 63 t19249 t19247)
(.stop 47 t19250 t19247))))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.left false 375000000000000000000000000
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t19251 t19153)
(.stop 95 t19252 t19153))
(.left true 215937500000000000000000000
(.stop 63 t19251 t19155)
(.left true 310859375000000000000000000
(.stop 63 t19253 t19155)
(.stop 95 t19254 t19155))))
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t19255 t19153)
(.left true 310859375000000000000000000
(.stop 63 t19256 t19153)
(.stop 63 t19257 t19153)))
(.left true 215937500000000000000000000
(.stop 95 t19255 t19155)
(.right false 257250000000000000000000000
(.left true 310859375000000000000000000
(.stop 63 t19256 t19164)
(.stop 63 t19257 t19164))
(.left true 310859375000000000000000000
(.stop 63 t19256 t19165)
(.stop 95 t19257 t19165))))))
(.left false 375000000000000000000000000
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t19251 t19160)
(.stop 63 t19251 t19159))
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t19253 t19160)
(.stop 95 t19253 t19159))
(.left false 312500000000000000000000000
(.stop 63 t19258 t19157)
(.stop 95 t19259 t19157))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t19251 t19162)
(.stop 95 t19251 t19161))
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t19253 t19162)
(.stop 95 t19253 t19161))
(.left false 312500000000000000000000000
(.stop 63 t19258 t19158)
(.stop 95 t19259 t19158)))))
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t19255 t19160)
(.stop 95 t19255 t19159))
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t19256 t19160)
(.stop 95 t19256 t19159))
(.right true 105000000000000000000000000
(.stop 95 t19257 t19160)
(.left false 437500000000000000000000000
(.stop 95 t19260 t19159)
(.stop 95 t19261 t19159)))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t19255 t19162)
(.stop 95 t19255 t19161))
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t19256 t19162)
(.stop 95 t19256 t19161))
(.right true 105000000000000000000000000
(.stop 95 t19257 t19162)
(.left false 437500000000000000000000000
(.stop 95 t19260 t19161)
(.stop 95 t19261 t19161))))))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.left false 375000000000000000000000000
(.left true 614609375000000000000000000
(.right false 171500000000000000000000000
(.stop 47 t19262 t19153)
(.stop 63 t19262 t19155))
(.right false 171500000000000000000000000
(.stop 47 t19263 t19153)
(.stop 47 t19263 t19155)))
(.left true 614609375000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t19264 t19153)
(.left false 437500000000000000000000000
(.stop 63 t19265 t19155)
(.right false 257250000000000000000000000
(.stop 63 t19266 t19164)
(.stop 63 t19266 t19165))))
(.right false 171500000000000000000000000
(.stop 63 t19267 t19153)
(.left false 437500000000000000000000000
(.stop 63 t19268 t19155)
(.stop 63 t19269 t19155)))))
(.left false 375000000000000000000000000
(.left true 614609375000000000000000000
(.right false 514500000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t19270 t19157)
(.stop 63 t19271 t19157))
(.left false 312500000000000000000000000
(.stop 63 t19270 t19158)
(.stop 95 t19271 t19158)))
(.right false 514500000000000000000000000
(.stop 63 t19263 t19157)
(.left false 312500000000000000000000000
(.stop 47 t19272 t19158)
(.stop 63 t19273 t19158))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t19265 t19160)
(.stop 95 t19265 t19159))
(.right true 105000000000000000000000000
(.stop 95 t19266 t19160)
(.stop 127 t19266 t19159)))
(.left false 437500000000000000000000000
(.stop 63 t19268 t19157)
(.stop 127 t19269 t19157)))
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t19265 t19162)
(.stop 95 t19265 t19161))
(.right true 105000000000000000000000000
(.stop 95 t19266 t19162)
(.left true 524433593750000000000000000
(.stop 95 t19274 t19161)
(.stop 95 t19275 t19161))))
(.left false 437500000000000000000000000
(.stop 95 t19268 t19158)
(.left true 714277343750000000000000000
(.stop 95 t19276 t19158)
(.stop 63 t19277 t19158)))))))
(.left false 375000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.stop 47 t19278 t19151)
(.stop 31 t19279 t19151))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t19278 t19157)
(.stop 63 t19278 t19158))
(.stop 47 t19279 t19247)))
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.stop 47 t19280 t19153)
(.stop 63 t19280 t19155))
(.stop 47 t19281 t19151))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 437500000000000000000000000
(.stop 47 t19282 t19157)
(.stop 63 t19283 t19157))
(.left false 437500000000000000000000000
(.stop 63 t19282 t19158)
(.stop 95 t19283 t19158)))
(.right false 514500000000000000000000000
(.stop 47 t19281 t19157)
(.stop 47 t19281 t19158))))))))
(.left true 2873750000000000000000000000
(.left false 250000000000000000000000000
(.left true 2038437500000000000000000000
(.right false 343000000000000000000000000
(.stop 47 t19284 t19151)
(.left false 125000000000000000000000000
(.stop 31 t19285 t19247)
(.stop 31 t19286 t19247)))
(.stop 31 t19287 t19288))
(.left true 2038437500000000000000000000
(.left false 375000000000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t19289 t19151)
(.stop 47 t19289 t19247))
(.right false 343000000000000000000000000
(.stop 47 t19290 t19151)
(.left true 1677734375000000000000000000
(.stop 31 t19291 t19247)
(.stop 23 t19292 t19247))))
(.left false 375000000000000000000000000
(.stop 23 t19293 t19288)
(.stop 23 t19294 t19288))))
(.left false 250000000000000000000000000
(.left true 3860937500000000000000000000
(.stop 23 t19295 t19288)
(.stop 15 t19296 t19288))
(.left true 3860937500000000000000000000
(.stop 23 t19297 t19288)
(.stop 23 t19298 t19288)))))
(.left true 1355000000000000000000000000
(.left false 750000000000000000000000000
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t19299 t19153)
(.left true 310859375000000000000000000
(.stop 63 t19300 t19153)
(.stop 95 t19301 t19153)))
(.left true 215937500000000000000000000
(.stop 63 t19302 t19153)
(.right false 85750000000000000000000000
(.stop 95 t19303 t19304)
(.stop 95 t19303 t19305))))
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t19299 t19155)
(.right false 257250000000000000000000000
(.left true 310859375000000000000000000
(.stop 63 t19300 t19164)
(.stop 95 t19301 t19164))
(.left true 310859375000000000000000000
(.stop 95 t19300 t19165)
(.stop 95 t19301 t19165))))
(.right false 257250000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t19302 t19164)
(.left true 310859375000000000000000000
(.stop 63 t19306 t19164)
(.stop 95 t19307 t19164)))
(.left true 215937500000000000000000000
(.stop 63 t19302 t19165)
(.right true 105000000000000000000000000
(.stop 191 t19303 t19309)
(.left true 310859375000000000000000000
(.stop 95 t19306 t19308)
(.stop 95 t19307 t19308)))))))
(.right false 514500000000000000000000000
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t19299 t19160)
(.stop 95 t19299 t19159))
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t19300 t19160)
(.stop 95 t19301 t19160))
(.left true 310859375000000000000000000
(.stop 95 t19300 t19159)
(.right false 428750000000000000000000000
(.stop 95 t19301 t19310)
(.stop 95 t19301 t19311)))))
(.right true 105000000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t19302 t19160)
(.left true 310859375000000000000000000
(.stop 95 t19306 t19160)
(.stop 127 t19307 t19160)))
(.left true 215937500000000000000000000
(.stop 95 t19302 t19159)
(.left true 310859375000000000000000000
(.stop 95 t19306 t19159)
(.right false 428750000000000000000000000
(.stop 95 t19307 t19310)
(.stop 127 t19307 t19311))))))
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t19299 t19162)
(.stop 95 t19299 t19161))
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t19300 t19162)
(.stop 95 t19301 t19162))
(.left true 310859375000000000000000000
(.stop 95 t19300 t19161)
(.left false 562500000000000000000000000
(.stop 95 t19312 t19161)
(.stop 95 t19313 t19161)))))
(.right true 105000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t19302 t19162)
(.left true 310859375000000000000000000
(.stop 95 t19306 t19162)
(.stop 127 t19307 t19162)))
(.left true 215937500000000000000000000
(.stop 95 t19302 t19161)
(.left true 310859375000000000000000000
(.stop 95 t19306 t19161)
(.left true 372558593750000000000000000
(.stop 95 t19314 t19161)
(.stop 127 t19315 t19161))))))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.left false 625000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t19316 t19153)
(.stop 95 t19317 t19153))
(.left false 562500000000000000000000000
(.stop 63 t19318 t19153)
(.stop 63 t19319 t19153)))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t19316 t19164)
(.stop 95 t19317 t19164))
(.left false 562500000000000000000000000
(.stop 95 t19316 t19165)
(.right true 105000000000000000000000000
(.stop 95 t19317 t19309)
(.stop 95 t19317 t19308))))
(.left false 562500000000000000000000000
(.right false 257250000000000000000000000
(.stop 63 t19318 t19164)
(.stop 63 t19318 t19165))
(.right false 257250000000000000000000000
(.stop 95 t19319 t19164)
(.left true 714277343750000000000000000
(.stop 95 t19320 t19165)
(.stop 63 t19321 t19165))))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t19322 t19304)
(.left false 687500000000000000000000000
(.stop 95 t19323 t19305)
(.stop 95 t19324 t19305)))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t19325 t19153)
(.stop 63 t19326 t19153))
(.left true 714277343750000000000000000
(.stop 127 t19327 t19153)
(.stop 95 t19328 t19153))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.stop 63 t19329 t19164)
(.stop 95 t19330 t19164))
(.right true 105000000000000000000000000
(.stop 95 t19324 t19332)
(.stop 95 t19324 t19331)))
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t19323 t19309)
(.stop 95 t19324 t19309))
(.left false 687500000000000000000000000
(.stop 127 t19323 t19308)
(.stop 127 t19324 t19308))))
(.right false 257250000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t19325 t19164)
(.stop 63 t19326 t19164))
(.left true 714277343750000000000000000
(.stop 127 t19327 t19164)
(.stop 95 t19328 t19164)))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.stop 127 t19325 t19165)
(.stop 95 t19326 t19165))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t19327 t19309)
(.stop 95 t19327 t19308))
(.right true 105000000000000000000000000
(.stop 95 t19328 t19309)
(.stop 95 t19328 t19308))))))))
(.left false 625000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t19316 t19160)
(.left true 524433593750000000000000000
(.stop 95 t19333 t19160)
(.stop 95 t19334 t19160)))
(.left false 562500000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t19316 t19310)
(.stop 95 t19316 t19311))
(.right false 428750000000000000000000000
(.stop 127 t19317 t19310)
(.left true 524433593750000000000000000
(.stop 95 t19333 t19311)
(.stop 95 t19334 t19311)))))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 63 t19335 t19160)
(.stop 95 t19335 t19159))
(.stop 95 t19336 t19157))
(.right true 105000000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t19320 t19160)
(.stop 63 t19321 t19160))
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.stop 95 t19320 t19310)
(.stop 95 t19320 t19311))
(.stop 95 t19321 t19159)))))
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t19316 t19162)
(.right true 61250000000000000000000000
(.stop 95 t19317 t19340)
(.stop 127 t19317 t19339)))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t19337 t19161)
(.stop 95 t19338 t19161))
(.left true 524433593750000000000000000
(.stop 95 t19333 t19161)
(.stop 127 t19334 t19161))))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t19335 t19162)
(.stop 95 t19335 t19161))
(.right true 105000000000000000000000000
(.stop 63 t19336 t19162)
(.stop 95 t19336 t19161)))
(.right true 105000000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t19320 t19162)
(.stop 95 t19321 t19162))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.stop 95 t19320 t19341)
(.stop 127 t19320 t19342))
(.stop 127 t19321 t19161))))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t19323 t19347)
(.stop 95 t19324 t19347))
(.left false 687500000000000000000000000
(.stop 159 t19323 t19345)
(.left true 524433593750000000000000000
(.stop 95 t19346 t19345)
(.stop 95 t19344 t19345))))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t19343 t19310)
(.left false 687500000000000000000000000
(.stop 95 t19330 t19310)
(.stop 95 t19344 t19310)))
(.left true 524433593750000000000000000
(.stop 95 t19343 t19311)
(.left false 687500000000000000000000000
(.stop 95 t19330 t19311)
(.stop 95 t19344 t19311)))))
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t19325 t19347)
(.stop 95 t19325 t19345))
(.stop 127 t19326 t19160))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t19327 t19347)
(.stop 127 t19327 t19345))
(.right true 61250000000000000000000000
(.stop 95 t19328 t19347)
(.right false 428750000000000000000000000
(.stop 95 t19328 t19350)
(.stop 95 t19328 t19351)))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.stop 95 t19325 t19310)
(.stop 127 t19325 t19311))
(.right false 428750000000000000000000000
(.stop 95 t19326 t19310)
(.stop 127 t19326 t19311)))
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.stop 127 t19327 t19310)
(.stop 159 t19327 t19311))
(.right false 428750000000000000000000000
(.stop 159 t19328 t19310)
(.left true 767670898437500000000000000
(.stop 127 t19348 t19311)
(.stop 127 t19349 t19311)))))))
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t19323 t19340)
(.stop 95 t19324 t19340))
(.left false 687500000000000000000000000
(.stop 127 t19323 t19339)
(.stop 127 t19324 t19339)))
(.left true 524433593750000000000000000
(.left false 687500000000000000000000000
(.stop 95 t19329 t19161)
(.stop 127 t19346 t19161))
(.left false 687500000000000000000000000
(.stop 159 t19330 t19161)
(.right false 600250000000000000000000000
(.stop 127 t19344 t19341)
(.stop 127 t19344 t19342)))))
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t19325 t19340)
(.stop 95 t19325 t19339))
(.right true 61250000000000000000000000
(.stop 63 t19326 t19340)
(.stop 95 t19326 t19339)))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t19327 t19340)
(.stop 127 t19327 t19339))
(.right true 61250000000000000000000000
(.stop 95 t19328 t19340)
(.right false 600250000000000000000000000
(.stop 95 t19328 t19362)
(.stop 127 t19328 t19363)))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.stop 159 t19325 t19341)
(.left true 663256835937500000000000000
(.stop 95 t19352 t19342)
(.stop 127 t19353 t19342)))
(.right false 600250000000000000000000000
(.stop 127 t19326 t19341)
(.left true 767670898437500000000000000
(.stop 127 t19354 t19342)
(.stop 127 t19355 t19342))))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t19327 t19357)
(.stop 159 t19327 t19356))
(.right true 131250000000000000000000000
(.stop 159 t19327 t19359)
(.stop 191 t19327 t19358)))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t19348 t19341)
(.stop 159 t19349 t19341))
(.left true 767670898437500000000000000
(.right true 131250000000000000000000000
(.stop 127 t19348 t19359)
(.stop 159 t19348 t19358))
(.left false 718750000000000000000000000
(.stop 127 t19360 t19342)
(.stop 159 t19361 t19342)))))))))))
(.left false 625000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 562500000000000000000000000
(.stop 47 t19364 t19153)
(.stop 63 t19365 t19153))
(.left false 562500000000000000000000000
(.stop 63 t19364 t19155)
(.left true 942089843750000000000000000
(.stop 63 t19366 t19155)
(.stop 47 t19367 t19155))))
(.left false 562500000000000000000000000
(.stop 47 t19368 t19151)
(.stop 47 t19369 t19151)))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 562500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t19370 t19157)
(.stop 47 t19371 t19157))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.stop 63 t19366 t19160)
(.stop 95 t19366 t19159))
(.stop 63 t19367 t19157)))
(.left false 562500000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t19370 t19158)
(.stop 47 t19371 t19158))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.stop 63 t19366 t19162)
(.stop 127 t19366 t19161))
(.stop 63 t19367 t19158))))
(.right false 514500000000000000000000000
(.left false 562500000000000000000000000
(.stop 47 t19368 t19157)
(.stop 47 t19369 t19157))
(.left false 562500000000000000000000000
(.stop 47 t19368 t19158)
(.stop 47 t19369 t19158)))))
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t19372 t19153)
(.left true 942089843750000000000000000
(.stop 95 t19373 t19153)
(.stop 63 t19374 t19153)))
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.right false 257250000000000000000000000
(.stop 63 t19375 t19164)
(.stop 63 t19375 t19165))
(.stop 63 t19376 t19155))
(.left true 942089843750000000000000000
(.right false 257250000000000000000000000
(.stop 95 t19373 t19164)
(.right true 105000000000000000000000000
(.stop 95 t19373 t19309)
(.stop 95 t19373 t19308)))
(.right false 257250000000000000000000000
(.stop 63 t19374 t19164)
(.stop 63 t19374 t19165)))))
(.left false 687500000000000000000000000
(.right false 171500000000000000000000000
(.stop 47 t19377 t19153)
(.stop 47 t19377 t19155))
(.right false 171500000000000000000000000
(.stop 63 t19378 t19153)
(.stop 95 t19378 t19155))))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t19375 t19160)
(.right false 428750000000000000000000000
(.stop 95 t19375 t19310)
(.stop 95 t19375 t19311)))
(.stop 95 t19376 t19157))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t19373 t19381)
(.stop 95 t19373 t19382))
(.right false 428750000000000000000000000
(.stop 127 t19373 t19310)
(.left true 881577148437500000000000000
(.stop 127 t19379 t19311)
(.stop 95 t19380 t19311))))
(.right true 105000000000000000000000000
(.stop 95 t19374 t19160)
(.right false 428750000000000000000000000
(.stop 95 t19374 t19310)
(.stop 95 t19374 t19311)))))
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.stop 127 t19375 t19162)
(.right false 600250000000000000000000000
(.stop 127 t19375 t19341)
(.stop 127 t19375 t19342)))
(.right true 105000000000000000000000000
(.stop 63 t19376 t19162)
(.stop 95 t19376 t19161)))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t19373 t19340)
(.stop 159 t19373 t19339))
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t19379 t19341)
(.stop 127 t19380 t19341))
(.left true 881577148437500000000000000
(.stop 159 t19379 t19342)
(.stop 127 t19380 t19342))))
(.right true 105000000000000000000000000
(.stop 95 t19374 t19162)
(.right false 600250000000000000000000000
(.stop 95 t19374 t19341)
(.stop 127 t19374 t19342))))))
(.right false 514500000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t19377 t19157)
(.left true 1207871093750000000000000000
(.stop 63 t19383 t19157)
(.stop 47 t19384 t19157)))
(.left false 687500000000000000000000000
(.stop 95 t19377 t19158)
(.left true 1207871093750000000000000000
(.stop 63 t19383 t19158)
(.stop 47 t19384 t19158)))))))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t19385 t19153)
(.right false 85750000000000000000000000
(.stop 95 t19386 t19304)
(.stop 95 t19386 t19305)))
(.left true 215937500000000000000000000
(.stop 63 t19387 t19153)
(.right false 85750000000000000000000000
(.stop 95 t19388 t19304)
(.stop 95 t19388 t19305))))
(.right false 257250000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t19385 t19164)
(.right true 105000000000000000000000000
(.stop 95 t19386 t19332)
(.stop 127 t19386 t19331)))
(.left true 215937500000000000000000000
(.stop 63 t19387 t19164)
(.right true 105000000000000000000000000
(.stop 127 t19388 t19332)
(.stop 127 t19388 t19331))))
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t19385 t19165)
(.right true 105000000000000000000000000
(.stop 159 t19386 t19309)
(.left true 310859375000000000000000000
(.stop 95 t19389 t19308)
(.stop 95 t19390 t19308))))
(.right true 105000000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t19387 t19309)
(.stop 159 t19388 t19309))
(.left true 215937500000000000000000000
(.stop 63 t19387 t19308)
(.left true 310859375000000000000000000
(.stop 95 t19391 t19308)
(.stop 95 t19392 t19308)))))))
(.right false 514500000000000000000000000
(.right true 105000000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t19385 t19160)
(.right true 61250000000000000000000000
(.stop 95 t19386 t19347)
(.left true 310859375000000000000000000
(.stop 95 t19389 t19345)
(.stop 95 t19390 t19345))))
(.left true 215937500000000000000000000
(.stop 95 t19387 t19160)
(.right true 61250000000000000000000000
(.stop 95 t19388 t19347)
(.left true 310859375000000000000000000
(.stop 95 t19391 t19345)
(.stop 95 t19392 t19345)))))
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t19393 t19310)
(.stop 95 t19393 t19311))
(.left false 875000000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t19389 t19159)
(.right false 428750000000000000000000000
(.stop 95 t19390 t19310)
(.stop 127 t19390 t19311)))
(.right false 428750000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t19391 t19310)
(.stop 95 t19392 t19310))
(.left true 310859375000000000000000000
(.stop 95 t19391 t19311)
(.stop 127 t19392 t19311))))))
(.right true 105000000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t19385 t19162)
(.right true 61250000000000000000000000
(.stop 95 t19386 t19340)
(.stop 191 t19386 t19339)))
(.left true 215937500000000000000000000
(.stop 95 t19387 t19162)
(.right true 61250000000000000000000000
(.stop 95 t19388 t19340)
(.stop 127 t19388 t19339))))
(.left true 215937500000000000000000000
(.stop 95 t19393 t19161)
(.left false 875000000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t19389 t19161)
(.right true 131250000000000000000000000
(.stop 127 t19390 t19395)
(.stop 159 t19390 t19394)))
(.left true 310859375000000000000000000
(.stop 95 t19391 t19161)
(.right true 131250000000000000000000000
(.stop 127 t19392 t19395)
(.stop 127 t19392 t19394))))))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 875000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t19396 t19304)
(.stop 95 t19397 t19304))
(.left false 812500000000000000000000000
(.stop 95 t19396 t19305)
(.stop 159 t19397 t19305)))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t19398 t19304)
(.stop 95 t19398 t19305))
(.right false 85750000000000000000000000
(.stop 95 t19399 t19304)
(.stop 127 t19399 t19305)))
(.right false 85750000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t19400 t19304)
(.left false 843750000000000000000000000
(.stop 95 t19401 t19304)
(.stop 95 t19402 t19304)))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t19400 t19404)
(.stop 95 t19400 t19403))
(.right true 105000000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t19401 t19404)
(.stop 127 t19402 t19404))
(.right false 128625000000000000000000000
(.stop 127 t19405 t19406)
(.stop 127 t19405 t19407)))))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t19396 t19332)
(.stop 127 t19397 t19332))
(.left false 812500000000000000000000000
(.stop 127 t19396 t19331)
(.stop 159 t19397 t19331)))
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t19396 t19309)
(.left true 524433593750000000000000000
(.stop 95 t19411 t19309)
(.stop 95 t19410 t19309)))
(.left true 524433593750000000000000000
(.stop 95 t19408 t19308)
(.left false 812500000000000000000000000
(.stop 95 t19409 t19308)
(.stop 95 t19410 t19308)))))
(.right false 257250000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t19398 t19332)
(.stop 95 t19398 t19331))
(.right true 105000000000000000000000000
(.stop 127 t19399 t19332)
(.stop 255 t19399 t19331)))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 127 t19400 t19332)
(.stop 159 t19400 t19331))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t19405 t19417)
(.left true 767670898437500000000000000
(.stop 95 t19413 t19416)
(.stop 127 t19415 t19416)))
(.right false 214375000000000000000000000
(.stop 159 t19405 t19412)
(.left true 767670898437500000000000000
(.stop 95 t19413 t19414)
(.stop 127 t19415 t19414))))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 127 t19398 t19309)
(.stop 127 t19398 t19308))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t19399 t19421)
(.stop 127 t19399 t19420))
(.left true 767670898437500000000000000
(.stop 127 t19418 t19308)
(.stop 127 t19419 t19308))))
(.right true 105000000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t19400 t19421)
(.stop 127 t19400 t19420))
(.right true 61250000000000000000000000
(.stop 159 t19405 t19421)
(.left true 767670898437500000000000000
(.stop 127 t19413 t19420)
(.stop 127 t19415 t19420))))
(.left true 714277343750000000000000000
(.right false 300125000000000000000000000
(.stop 127 t19400 t19422)
(.stop 127 t19400 t19423))
(.left true 767670898437500000000000000
(.stop 191 t19413 t19308)
(.left false 843750000000000000000000000
(.stop 127 t19424 t19308)
(.stop 159 t19425 t19308)))))))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t19426 t19304)
(.stop 95 t19427 t19304))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t19428 t19305)
(.stop 95 t19429 t19305))
(.left true 524433593750000000000000000
(.stop 95 t19430 t19305)
(.stop 95 t19431 t19305))))
(.left false 937500000000000000000000000
(.right false 85750000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t19432 t19304)
(.left false 906250000000000000000000000
(.stop 127 t19433 t19304)
(.left true 767670898437500000000000000
(.stop 95 t19434 t19304)
(.stop 95 t19435 t19304))))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 127 t19432 t19404)
(.stop 159 t19432 t19403))
(.right true 105000000000000000000000000
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.stop 95 t19437 t19404)
(.stop 95 t19438 t19404))
(.left true 767670898437500000000000000
(.stop 95 t19434 t19404)
(.right false 128625000000000000000000000
(.stop 95 t19435 t19439)
(.stop 95 t19435 t19440))))
(.right false 128625000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t19433 t19406)
(.stop 127 t19436 t19406))
(.left false 906250000000000000000000000
(.stop 127 t19433 t19407)
(.stop 159 t19436 t19407))))))
(.right false 85750000000000000000000000
(.left true 714277343750000000000000000
(.left false 968750000000000000000000000
(.stop 95 t19441 t19304)
(.stop 95 t19442 t19304))
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 95 t19443 t19304)
(.right false 42875000000000000000000000
(.stop 95 t19444 t19445)
(.stop 127 t19444 t19446)))
(.left true 767670898437500000000000000
(.stop 127 t19447 t19304)
(.right false 42875000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t19448 t19445)
(.stop 127 t19449 t19445))
(.left false 984375000000000000000000000
(.stop 127 t19448 t19446)
(.left true 795257568359375000000000000
(.stop 95 t19450 t19446)
(.stop 127 t19451 t19446)))))))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t19441 t19404)
(.stop 127 t19442 t19404))
(.right false 128625000000000000000000000
(.stop 95 t19452 t19406)
(.stop 95 t19452 t19407)))
(.right true 105000000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t19443 t19404)
(.right false 128625000000000000000000000
(.stop 127 t19444 t19439)
(.stop 191 t19444 t19440)))
(.left true 767670898437500000000000000
(.right false 128625000000000000000000000
(.stop 95 t19447 t19439)
(.stop 127 t19447 t19440))
(.right false 128625000000000000000000000
(.right true 61250000000000000000000000
(.stop 159 t19453 t19455)
(.stop 127 t19453 t19454))
(.right true 61250000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t19448 t19457)
(.stop 127 t19449 t19457))
(.stop 127 t19453 t19456)))))
(.right false 128625000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 95 t19443 t19406)
(.stop 127 t19444 t19406))
(.left true 767670898437500000000000000
(.stop 95 t19447 t19406)
(.stop 127 t19453 t19406)))
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 95 t19443 t19407)
(.stop 127 t19444 t19407))
(.left true 767670898437500000000000000
(.stop 95 t19447 t19407)
(.stop 127 t19453 t19407)))))))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t19428 t19332)
(.stop 95 t19429 t19332))
(.left true 524433593750000000000000000
(.stop 95 t19430 t19332)
(.stop 95 t19431 t19332)))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t19428 t19331)
(.stop 95 t19429 t19331))
(.left true 524433593750000000000000000
(.stop 95 t19430 t19331)
(.stop 95 t19431 t19331))))
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t19426 t19421)
(.stop 127 t19426 t19420))
(.right true 61250000000000000000000000
(.stop 95 t19427 t19421)
(.stop 127 t19427 t19420)))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t19428 t19308)
(.stop 127 t19429 t19308))
(.left true 524433593750000000000000000
(.stop 95 t19430 t19308)
(.stop 127 t19431 t19308)))))
(.right false 257250000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t19432 t19417)
(.stop 127 t19432 t19416))
(.right false 214375000000000000000000000
(.stop 127 t19432 t19412)
(.stop 127 t19432 t19414)))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t19433 t19417)
(.left true 767670898437500000000000000
(.stop 95 t19434 t19417)
(.stop 95 t19435 t19417)))
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.stop 95 t19437 t19416)
(.stop 95 t19438 t19416))
(.left true 767670898437500000000000000
(.stop 127 t19434 t19416)
(.stop 127 t19435 t19416))))
(.right false 214375000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t19433 t19412)
(.left true 767670898437500000000000000
(.stop 95 t19434 t19412)
(.stop 127 t19435 t19412)))
(.left true 767670898437500000000000000
(.stop 127 t19458 t19414)
(.left false 906250000000000000000000000
(.stop 127 t19438 t19414)
(.stop 127 t19435 t19414))))))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t19452 t19417)
(.stop 159 t19452 t19416))
(.right false 214375000000000000000000000
(.stop 127 t19452 t19412)
(.stop 127 t19452 t19414)))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 95 t19443 t19417)
(.right false 214375000000000000000000000
(.stop 127 t19444 t19461)
(.stop 127 t19444 t19462)))
(.left true 767670898437500000000000000
(.stop 127 t19447 t19417)
(.right false 214375000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t19448 t19461)
(.stop 127 t19449 t19461))
(.left false 984375000000000000000000000
(.stop 127 t19448 t19462)
(.stop 127 t19449 t19462)))))
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t19443 t19416)
(.right false 214375000000000000000000000
(.stop 127 t19444 t19459)
(.stop 127 t19444 t19460)))
(.left true 767670898437500000000000000
(.stop 127 t19447 t19416)
(.right false 214375000000000000000000000
(.stop 127 t19453 t19459)
(.stop 159 t19453 t19460)))))
(.right false 214375000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 95 t19443 t19412)
(.stop 127 t19444 t19412))
(.left true 767670898437500000000000000
(.stop 127 t19447 t19412)
(.stop 159 t19453 t19412)))
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t19443 t19414)
(.stop 127 t19444 t19414))
(.left true 767670898437500000000000000
(.stop 127 t19447 t19414)
(.stop 159 t19453 t19414)))))))
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 127 t19432 t19421)
(.stop 127 t19432 t19420))
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t19433 t19421)
(.left true 767670898437500000000000000
(.stop 95 t19434 t19421)
(.stop 127 t19435 t19421)))
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.stop 95 t19437 t19420)
(.stop 127 t19438 t19420))
(.left true 767670898437500000000000000
(.stop 127 t19434 t19420)
(.stop 127 t19435 t19420)))))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 127 t19452 t19421)
(.stop 127 t19452 t19420))
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t19443 t19421)
(.right true 32812500000000000000000000
(.stop 127 t19444 t19467)
(.stop 127 t19444 t19466)))
(.left true 767670898437500000000000000
(.stop 127 t19447 t19421)
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t19448 t19467)
(.stop 127 t19449 t19467))
(.stop 159 t19453 t19466))))
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t19443 t19420)
(.right false 300125000000000000000000000
(.stop 127 t19444 t19464)
(.stop 127 t19444 t19465)))
(.left true 767670898437500000000000000
(.stop 127 t19447 t19420)
(.right false 300125000000000000000000000
(.stop 159 t19453 t19464)
(.stop 159 t19453 t19465)))))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right false 300125000000000000000000000
(.stop 127 t19432 t19422)
(.stop 159 t19432 t19423))
(.left true 767670898437500000000000000
(.right false 300125000000000000000000000
(.stop 159 t19458 t19422)
(.stop 159 t19458 t19423))
(.left false 906250000000000000000000000
(.stop 359 t19438 t19308)
(.right false 300125000000000000000000000
(.stop 127 t19435 t19422)
(.stop 159 t19435 t19423)))))
(.left true 714277343750000000000000000
(.right false 300125000000000000000000000
(.stop 159 t19452 t19422)
(.stop 159 t19452 t19423))
(.right false 300125000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t19443 t19422)
(.stop 159 t19444 t19422))
(.left true 767670898437500000000000000
(.stop 127 t19447 t19422)
(.stop 159 t19453 t19422)))
(.left true 767670898437500000000000000
(.stop 255 t19463 t19423)
(.left false 968750000000000000000000000
(.stop 191 t19444 t19423)
(.stop 255 t19453 t19423)))))))))))
(.left false 875000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t19468 t19304)
(.stop 95 t19468 t19305))
(.stop 95 t19469 t19153))
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t19470 t19304)
(.stop 95 t19471 t19304))
(.left false 843750000000000000000000000
(.stop 95 t19470 t19305)
(.left true 881577148437500000000000000
(.stop 95 t19472 t19305)
(.stop 95 t19473 t19305))))
(.right false 85750000000000000000000000
(.stop 95 t19474 t19304)
(.left false 843750000000000000000000000
(.stop 95 t19475 t19305)
(.stop 95 t19476 t19305)))))
(.left false 812500000000000000000000000
(.right false 257250000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t19468 t19332)
(.stop 127 t19468 t19331))
(.stop 95 t19469 t19164))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.left true 881577148437500000000000000
(.stop 95 t19477 t19309)
(.stop 95 t19478 t19309))
(.left true 881577148437500000000000000
(.stop 127 t19477 t19308)
(.stop 95 t19478 t19308)))
(.right true 105000000000000000000000000
(.stop 95 t19469 t19309)
(.stop 95 t19469 t19308))))
(.right false 257250000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t19470 t19332)
(.left true 881577148437500000000000000
(.stop 95 t19472 t19332)
(.stop 95 t19473 t19332)))
(.left true 881577148437500000000000000
(.left false 843750000000000000000000000
(.stop 95 t19479 t19331)
(.stop 95 t19472 t19331))
(.left false 843750000000000000000000000
(.stop 95 t19480 t19331)
(.stop 95 t19473 t19331))))
(.right true 105000000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t19475 t19332)
(.stop 95 t19476 t19332))
(.left false 843750000000000000000000000
(.stop 95 t19475 t19331)
(.stop 95 t19476 t19331))))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t19470 t19421)
(.stop 95 t19471 t19421))
(.left false 843750000000000000000000000
(.stop 95 t19470 t19420)
(.stop 127 t19471 t19420)))
(.left true 881577148437500000000000000
(.left false 843750000000000000000000000
(.stop 127 t19479 t19308)
(.stop 127 t19472 t19308))
(.left false 843750000000000000000000000
(.stop 95 t19480 t19308)
(.stop 127 t19473 t19308))))
(.right true 105000000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t19475 t19309)
(.stop 127 t19476 t19309))
(.left true 1004975585937500000000000000
(.stop 127 t19481 t19308)
(.stop 95 t19482 t19308)))))))
(.right false 171500000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t19483 t19153)
(.left true 1207871093750000000000000000
(.stop 63 t19484 t19153)
(.stop 47 t19485 t19153)))
(.left false 812500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 63 t19486 t19155)
(.stop 47 t19487 t19155))
(.left true 1207871093750000000000000000
(.right false 257250000000000000000000000
(.stop 63 t19484 t19164)
(.stop 95 t19484 t19165))
(.stop 47 t19485 t19155)))))
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t19488 t19304)
(.left true 881577148437500000000000000
(.stop 95 t19489 t19304)
(.stop 95 t19490 t19304)))
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.right false 128625000000000000000000000
(.stop 95 t19491 t19492)
(.stop 95 t19491 t19493))
(.stop 127 t19494 t19305))
(.left true 881577148437500000000000000
(.right false 128625000000000000000000000
(.stop 95 t19489 t19492)
(.stop 191 t19489 t19493))
(.right false 128625000000000000000000000
(.stop 95 t19490 t19492)
(.stop 127 t19490 t19493)))))
(.right false 85750000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t19495 t19304)
(.left true 1004975585937500000000000000
(.stop 95 t19496 t19304)
(.stop 95 t19497 t19304)))
(.left false 906250000000000000000000000
(.left true 1004975585937500000000000000
(.stop 95 t19498 t19305)
(.stop 63 t19499 t19305))
(.left true 1004975585937500000000000000
(.stop 127 t19496 t19305)
(.stop 95 t19497 t19305)))))
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.right false 42875000000000000000000000
(.stop 95 t19500 t19445)
(.stop 127 t19500 t19446))
(.right false 42875000000000000000000000
(.stop 95 t19501 t19445)
(.stop 127 t19501 t19446)))
(.left true 881577148437500000000000000
(.right false 42875000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t19502 t19445)
(.left true 852210693359375000000000000
(.stop 127 t19503 t19445)
(.stop 127 t19504 t19445)))
(.left false 984375000000000000000000000
(.left true 852210693359375000000000000
(.stop 127 t19505 t19446)
(.stop 127 t19506 t19446))
(.left true 852210693359375000000000000
(.right true 105000000000000000000000000
(.stop 127 t19503 t19508)
(.stop 127 t19503 t19507))
(.right true 105000000000000000000000000
(.stop 127 t19504 t19508)
(.stop 127 t19504 t19507)))))
(.right false 42875000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t19509 t19445)
(.left true 911536865234375000000000000
(.stop 127 t19510 t19445)
(.stop 127 t19511 t19445)))
(.left false 984375000000000000000000000
(.left true 911536865234375000000000000
(.stop 127 t19512 t19446)
(.stop 95 t19513 t19446))
(.left true 911536865234375000000000000
(.right true 105000000000000000000000000
(.stop 127 t19510 t19508)
(.stop 127 t19510 t19507))
(.stop 127 t19511 t19446))))))
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.right true 105000000000000000000000000
(.right false 128625000000000000000000000
(.stop 127 t19500 t19439)
(.right true 61250000000000000000000000
(.stop 127 t19500 t19457)
(.stop 127 t19500 t19456)))
(.right false 128625000000000000000000000
(.stop 127 t19500 t19406)
(.stop 127 t19500 t19407)))
(.right false 128625000000000000000000000
(.right true 105000000000000000000000000
(.stop 127 t19501 t19439)
(.stop 127 t19501 t19406))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t19501 t19457)
(.stop 127 t19501 t19456))
(.stop 127 t19501 t19407))))
(.left true 881577148437500000000000000
(.right true 105000000000000000000000000
(.right false 128625000000000000000000000
(.left false 984375000000000000000000000
(.left true 852210693359375000000000000
(.stop 127 t19505 t19439)
(.stop 127 t19506 t19439))
(.left true 852210693359375000000000000
(.right true 61250000000000000000000000
(.stop 127 t19503 t19455)
(.stop 127 t19503 t19454))
(.right true 61250000000000000000000000
(.stop 127 t19504 t19455)
(.stop 127 t19504 t19454))))
(.right true 61250000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t19502 t19457)
(.left true 852210693359375000000000000
(.stop 127 t19503 t19457)
(.stop 127 t19504 t19457)))
(.left false 984375000000000000000000000
(.stop 127 t19502 t19456)
(.left true 852210693359375000000000000
(.stop 127 t19503 t19456)
(.stop 127 t19504 t19456)))))
(.right false 128625000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t19502 t19406)
(.left true 852210693359375000000000000
(.stop 127 t19503 t19406)
(.stop 127 t19504 t19406)))
(.left false 984375000000000000000000000
(.stop 127 t19502 t19407)
(.left true 852210693359375000000000000
(.stop 127 t19503 t19407)
(.stop 127 t19504 t19407)))))
(.right true 105000000000000000000000000
(.right false 128625000000000000000000000
(.left false 984375000000000000000000000
(.left true 911536865234375000000000000
(.stop 127 t19512 t19439)
(.stop 95 t19513 t19439))
(.left true 911536865234375000000000000
(.right true 61250000000000000000000000
(.stop 127 t19510 t19455)
(.stop 127 t19510 t19454))
(.stop 191 t19511 t19439)))
(.right true 61250000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t19509 t19457)
(.left true 911536865234375000000000000
(.stop 127 t19510 t19457)
(.stop 127 t19511 t19457)))
(.left false 984375000000000000000000000
(.stop 127 t19509 t19456)
(.left true 911536865234375000000000000
(.stop 127 t19510 t19456)
(.stop 127 t19511 t19456)))))
(.right false 128625000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t19509 t19406)
(.left true 911536865234375000000000000
(.stop 127 t19510 t19406)
(.stop 127 t19511 t19406)))
(.left false 984375000000000000000000000
(.stop 127 t19509 t19407)
(.stop 255 t19514 t19407)))))))
(.right false 85750000000000000000000000
(.left false 968750000000000000000000000
(.left true 1004975585937500000000000000
(.stop 127 t19515 t19304)
(.stop 95 t19516 t19304))
(.left true 1004975585937500000000000000
(.right false 42875000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t19517 t19445)
(.stop 127 t19518 t19445))
(.left false 984375000000000000000000000
(.stop 95 t19517 t19446)
(.stop 127 t19518 t19446)))
(.stop 95 t19519 t19304)))
(.left false 968750000000000000000000000
(.left true 1004975585937500000000000000
(.right false 128625000000000000000000000
(.stop 127 t19515 t19492)
(.right true 105000000000000000000000000
(.stop 127 t19515 t19440)
(.stop 95 t19515 t19407)))
(.stop 95 t19516 t19305))
(.left true 1004975585937500000000000000
(.right false 128625000000000000000000000
(.right true 105000000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t19517 t19439)
(.stop 159 t19518 t19439))
(.left false 984375000000000000000000000
(.stop 95 t19517 t19406)
(.stop 127 t19518 t19406)))
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t19517 t19457)
(.stop 127 t19518 t19457))
(.left false 984375000000000000000000000
(.stop 95 t19517 t19456)
(.stop 127 t19518 t19456)))
(.left false 984375000000000000000000000
(.stop 127 t19517 t19407)
(.stop 127 t19518 t19407))))
(.right false 128625000000000000000000000
(.stop 95 t19519 t19492)
(.stop 127 t19519 t19493)))))))
(.left false 937500000000000000000000000
(.right false 257250000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t19491 t19332)
(.stop 127 t19494 t19332))
(.left true 881577148437500000000000000
(.right true 61250000000000000000000000
(.stop 95 t19489 t19417)
(.stop 127 t19489 t19416))
(.right true 61250000000000000000000000
(.stop 95 t19490 t19417)
(.stop 127 t19490 t19416))))
(.left false 906250000000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t19488 t19412)
(.stop 159 t19488 t19414))
(.right false 214375000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t19489 t19412)
(.stop 127 t19490 t19412))
(.left true 881577148437500000000000000
(.stop 127 t19489 t19414)
(.stop 127 t19490 t19414)))))
(.right true 105000000000000000000000000
(.left false 906250000000000000000000000
(.stop 191 t19495 t19332)
(.left true 1004975585937500000000000000
(.stop 127 t19496 t19332)
(.stop 95 t19497 t19332)))
(.left false 906250000000000000000000000
(.left true 1004975585937500000000000000
(.stop 95 t19498 t19331)
(.stop 95 t19499 t19331))
(.left true 1004975585937500000000000000
(.stop 127 t19496 t19331)
(.stop 95 t19497 t19331)))))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t19488 t19421)
(.left true 881577148437500000000000000
(.stop 127 t19489 t19421)
(.stop 95 t19490 t19421)))
(.left false 906250000000000000000000000
(.stop 191 t19488 t19420)
(.left true 881577148437500000000000000
(.stop 127 t19489 t19420)
(.stop 127 t19490 t19420))))
(.left true 881577148437500000000000000
(.left false 906250000000000000000000000
(.stop 255 t19491 t19308)
(.right false 300125000000000000000000000
(.stop 159 t19489 t19422)
(.stop 159 t19489 t19423)))
(.left false 906250000000000000000000000
(.stop 159 t19494 t19308)
(.right false 300125000000000000000000000
(.stop 127 t19490 t19422)
(.stop 159 t19490 t19423)))))
(.right true 105000000000000000000000000
(.left false 906250000000000000000000000
(.left true 1004975585937500000000000000
(.stop 95 t19498 t19309)
(.stop 95 t19499 t19309))
(.left true 1004975585937500000000000000
(.right true 61250000000000000000000000
(.stop 95 t19496 t19421)
(.stop 95 t19496 t19420))
(.stop 95 t19497 t19309)))
(.left false 906250000000000000000000000
(.left true 1004975585937500000000000000
(.stop 127 t19498 t19308)
(.stop 95 t19499 t19308))
(.left true 1004975585937500000000000000
(.stop 159 t19496 t19308)
(.stop 95 t19497 t19308))))))
(.right false 257250000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.right true 61250000000000000000000000
(.left true 852210693359375000000000000
(.stop 127 t19526 t19417)
(.stop 127 t19527 t19417))
(.right false 214375000000000000000000000
(.stop 127 t19500 t19459)
(.stop 127 t19500 t19460)))
(.right true 61250000000000000000000000
(.left false 953125000000000000000000000
(.stop 95 t19528 t19417)
(.stop 127 t19529 t19417))
(.right false 214375000000000000000000000
(.stop 127 t19501 t19459)
(.stop 127 t19501 t19460))))
(.left true 881577148437500000000000000
(.right true 61250000000000000000000000
(.left false 984375000000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t19502 t19461)
(.stop 159 t19502 t19462))
(.right false 214375000000000000000000000
(.left true 852210693359375000000000000
(.stop 127 t19503 t19461)
(.stop 159 t19504 t19461))
(.left true 852210693359375000000000000
(.stop 159 t19503 t19462)
(.right true 32812500000000000000000000
(.stop 127 t19504 t19531)
(.stop 127 t19504 t19530)))))
(.right false 214375000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t19502 t19459)
(.left true 852210693359375000000000000
(.stop 127 t19503 t19459)
(.stop 127 t19504 t19459)))
(.left false 984375000000000000000000000
(.stop 127 t19502 t19460)
(.stop 255 t19520 t19460))))
(.right true 61250000000000000000000000
(.left false 984375000000000000000000000
(.left true 911536865234375000000000000
(.right false 214375000000000000000000000
(.stop 127 t19512 t19461)
(.stop 127 t19512 t19462))
(.stop 127 t19513 t19417))
(.left true 911536865234375000000000000
(.right false 214375000000000000000000000
(.stop 159 t19510 t19461)
(.right true 32812500000000000000000000
(.stop 127 t19510 t19531)
(.stop 127 t19510 t19530)))
(.right false 214375000000000000000000000
(.stop 127 t19511 t19461)
(.stop 127 t19511 t19462))))
(.right false 214375000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t19509 t19459)
(.left true 911536865234375000000000000
(.stop 127 t19510 t19459)
(.stop 127 t19511 t19459)))
(.left false 984375000000000000000000000
(.stop 127 t19509 t19460)
(.stop 191 t19514 t19460))))))
(.right false 214375000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.stop 159 t19500 t19412)
(.stop 159 t19501 t19412))
(.left true 881577148437500000000000000
(.left false 984375000000000000000000000
(.stop 159 t19502 t19412)
(.stop 191 t19520 t19412))
(.left false 984375000000000000000000000
(.stop 127 t19509 t19412)
(.stop 191 t19514 t19412))))
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.stop 159 t19500 t19414)
(.stop 159 t19501 t19414))
(.left true 881577148437500000000000000
(.right true 131250000000000000000000000
(.stop 191 t19521 t19523)
(.stop 159 t19521 t19522))
(.left true 911536865234375000000000000
(.stop 191 t19524 t19414)
(.stop 191 t19525 t19414))))))
(.right true 105000000000000000000000000
(.left false 968750000000000000000000000
(.left true 1004975585937500000000000000
(.right true 61250000000000000000000000
(.stop 127 t19515 t19417)
(.stop 159 t19515 t19416))
(.stop 95 t19516 t19332))
(.left true 1004975585937500000000000000
(.right true 61250000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t19517 t19417)
(.left true 973236083984375000000000000
(.stop 127 t19533 t19417)
(.stop 95 t19534 t19417)))
(.right false 214375000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t19517 t19459)
(.stop 127 t19518 t19459))
(.stop 255 t19532 t19460)))
(.right true 61250000000000000000000000
(.stop 95 t19519 t19417)
(.stop 127 t19519 t19416))))
(.left false 968750000000000000000000000
(.left true 1004975585937500000000000000
(.right false 214375000000000000000000000
(.stop 127 t19515 t19412)
(.stop 127 t19515 t19414))
(.stop 95 t19516 t19331))
(.left true 1004975585937500000000000000
(.right false 214375000000000000000000000
(.stop 191 t19532 t19412)
(.stop 255 t19532 t19414))
(.right false 214375000000000000000000000
(.stop 95 t19519 t19412)
(.stop 127 t19519 t19414))))))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.right true 32812500000000000000000000
(.stop 127 t19500 t19467)
(.stop 127 t19500 t19466))
(.right true 32812500000000000000000000
(.stop 127 t19501 t19467)
(.stop 127 t19501 t19466)))
(.left true 881577148437500000000000000
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t19502 t19467)
(.left true 852210693359375000000000000
(.stop 127 t19503 t19467)
(.stop 127 t19504 t19467)))
(.left false 984375000000000000000000000
(.stop 127 t19502 t19466)
(.left true 852210693359375000000000000
(.stop 127 t19503 t19466)
(.stop 127 t19504 t19466))))
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t19509 t19467)
(.left true 911536865234375000000000000
(.stop 127 t19510 t19467)
(.stop 127 t19511 t19467)))
(.left false 984375000000000000000000000
(.stop 127 t19509 t19466)
(.left true 911536865234375000000000000
(.stop 127 t19510 t19466)
(.stop 127 t19511 t19466))))))
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.right false 300125000000000000000000000
(.stop 127 t19500 t19464)
(.stop 159 t19500 t19465))
(.right false 300125000000000000000000000
(.stop 127 t19501 t19464)
(.stop 159 t19501 t19465)))
(.left true 881577148437500000000000000
(.right false 300125000000000000000000000
(.left false 984375000000000000000000000
(.stop 159 t19502 t19464)
(.stop 191 t19520 t19464))
(.right true 85312500000000000000000000
(.stop 159 t19521 t19541)
(.stop 159 t19521 t19540)))
(.right false 300125000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t19509 t19464)
(.stop 159 t19514 t19464))
(.left false 984375000000000000000000000
(.stop 127 t19509 t19465)
(.stop 159 t19514 t19465))))))
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.right false 300125000000000000000000000
(.stop 255 t19500 t19422)
(.right true 131250000000000000000000000
(.stop 159 t19500 t19536)
(.stop 159 t19500 t19535)))
(.right false 300125000000000000000000000
(.stop 191 t19501 t19422)
(.right true 131250000000000000000000000
(.stop 159 t19501 t19536)
(.stop 159 t19501 t19535))))
(.left true 881577148437500000000000000
(.right false 300125000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t19521 t19538)
(.stop 159 t19521 t19537))
(.right true 131250000000000000000000000
(.stop 191 t19521 t19536)
(.stop 191 t19521 t19535)))
(.right false 300125000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t19539 t19538)
(.stop 159 t19539 t19537))
(.right true 131250000000000000000000000
(.stop 191 t19539 t19536)
(.stop 159 t19539 t19535))))))
(.right true 105000000000000000000000000
(.left false 968750000000000000000000000
(.left true 1004975585937500000000000000
(.right true 61250000000000000000000000
(.stop 127 t19515 t19421)
(.stop 127 t19515 t19420))
(.stop 127 t19516 t19309))
(.left true 1004975585937500000000000000
(.right true 61250000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t19517 t19421)
(.left true 973236083984375000000000000
(.stop 127 t19533 t19421)
(.stop 95 t19534 t19421)))
(.right false 300125000000000000000000000
(.stop 191 t19532 t19464)
(.stop 191 t19532 t19465)))
(.right true 61250000000000000000000000
(.stop 95 t19519 t19421)
(.stop 127 t19519 t19420))))
(.left false 968750000000000000000000000
(.left true 1004975585937500000000000000
(.right false 300125000000000000000000000
(.stop 127 t19515 t19422)
(.stop 159 t19515 t19423))
(.stop 127 t19516 t19308))
(.left true 1004975585937500000000000000
(.right false 300125000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t19532 t19538)
(.stop 159 t19532 t19537))
(.right true 131250000000000000000000000
(.stop 159 t19532 t19536)
(.stop 159 t19532 t19535)))
(.stop 191 t19519 t19308))))))))
(.right false 171500000000000000000000000
(.left false 937500000000000000000000000
(.left true 1207871093750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t19542 t19304)
(.stop 95 t19542 t19305))
(.stop 63 t19543 t19153))
(.left true 1207871093750000000000000000
(.right false 85750000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t19544 t19304)
(.stop 95 t19545 t19304))
(.left false 968750000000000000000000000
(.stop 95 t19544 t19305)
(.stop 127 t19545 t19305)))
(.stop 63 t19546 t19153)))
(.left false 937500000000000000000000000
(.left true 1207871093750000000000000000
(.right false 257250000000000000000000000
(.left false 906250000000000000000000000
(.stop 63 t19547 t19164)
(.stop 95 t19548 t19164))
(.right true 105000000000000000000000000
(.stop 95 t19542 t19309)
(.stop 127 t19542 t19308)))
(.stop 63 t19543 t19155))
(.left true 1207871093750000000000000000
(.right false 257250000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t19544 t19164)
(.right true 105000000000000000000000000
(.stop 127 t19545 t19332)
(.stop 127 t19545 t19331)))
(.right true 105000000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t19544 t19309)
(.left true 1137866210937500000000000000
(.stop 95 t19549 t19309)
(.stop 95 t19550 t19309)))
(.left false 968750000000000000000000000
(.stop 95 t19544 t19308)
(.stop 127 t19545 t19308))))
(.right false 257250000000000000000000000
(.stop 63 t19546 t19164)
(.stop 95 t19546 t19165))))))))
(.left true 823437500000000000000000000
(.left false 875000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t19396 t19347)
(.stop 127 t19397 t19347))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t19551 t19345)
(.stop 95 t19409 t19345))
(.right false 428750000000000000000000000
(.stop 127 t19397 t19350)
(.stop 127 t19397 t19351))))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t19408 t19310)
(.left false 812500000000000000000000000
(.stop 95 t19409 t19310)
(.stop 127 t19410 t19310)))
(.left true 524433593750000000000000000
(.stop 127 t19408 t19311)
(.left false 812500000000000000000000000
(.stop 127 t19409 t19311)
(.stop 127 t19410 t19311)))))
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t19398 t19347)
(.right false 428750000000000000000000000
(.stop 95 t19398 t19350)
(.stop 127 t19398 t19351)))
(.right true 61250000000000000000000000
(.stop 127 t19399 t19347)
(.right false 428750000000000000000000000
(.stop 127 t19399 t19350)
(.stop 127 t19399 t19351))))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 127 t19400 t19347)
(.right false 428750000000000000000000000
(.stop 127 t19400 t19350)
(.stop 127 t19400 t19351)))
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.stop 95 t19413 t19558)
(.stop 95 t19415 t19558))
(.left true 767670898437500000000000000
(.stop 95 t19413 t19559)
(.stop 95 t19415 t19559)))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t19413 t19350)
(.stop 127 t19415 t19350))
(.left true 767670898437500000000000000
(.stop 127 t19413 t19351)
(.stop 127 t19415 t19351))))))
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t19398 t19310)
(.right true 131250000000000000000000000
(.stop 159 t19400 t19553)
(.stop 159 t19400 t19552)))
(.left false 812500000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t19398 t19555)
(.stop 159 t19398 t19554))
(.right true 131250000000000000000000000
(.stop 159 t19400 t19555)
(.stop 191 t19400 t19554))))
(.left false 812500000000000000000000000
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t19418 t19310)
(.stop 159 t19419 t19310))
(.left true 767670898437500000000000000
(.stop 191 t19418 t19311)
(.left false 781250000000000000000000000
(.stop 127 t19556 t19311)
(.stop 159 t19557 t19311))))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.right true 131250000000000000000000000
(.stop 159 t19413 t19553)
(.stop 159 t19413 t19552))
(.left false 843750000000000000000000000
(.stop 159 t19424 t19310)
(.stop 191 t19425 t19310)))
(.right true 131250000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t19413 t19555)
(.stop 191 t19415 t19555))
(.left true 767670898437500000000000000
(.stop 191 t19413 t19554)
(.stop 319 t19415 t19554))))))))
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t19396 t19340)
(.stop 127 t19397 t19340))
(.left false 812500000000000000000000000
(.stop 159 t19396 t19339)
(.stop 191 t19397 t19339)))
(.left true 524433593750000000000000000
(.right true 131250000000000000000000000
(.stop 127 t19408 t19395)
(.stop 159 t19408 t19394))
(.left false 812500000000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t19409 t19395)
(.stop 191 t19409 t19394))
(.right true 131250000000000000000000000
(.stop 159 t19410 t19395)
(.stop 191 t19410 t19394)))))
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t19398 t19340)
(.stop 159 t19398 t19339))
(.right true 61250000000000000000000000
(.stop 127 t19399 t19340)
(.right false 600250000000000000000000000
(.stop 159 t19399 t19362)
(.left true 767670898437500000000000000
(.stop 127 t19418 t19363)
(.stop 127 t19419 t19363)))))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 127 t19400 t19340)
(.right false 600250000000000000000000000
(.stop 127 t19400 t19362)
(.stop 127 t19400 t19363)))
(.right true 61250000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t19413 t19340)
(.left false 843750000000000000000000000
(.stop 95 t19424 t19340)
(.stop 95 t19425 t19340)))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t19413 t19362)
(.stop 159 t19415 t19362))
(.left true 767670898437500000000000000
(.stop 127 t19413 t19363)
(.stop 159 t19415 t19363))))))
(.left true 714277343750000000000000000
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t19398 t19357)
(.stop 191 t19398 t19356))
(.right true 131250000000000000000000000
(.stop 159 t19398 t19359)
(.stop 255 t19398 t19358)))
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.stop 159 t19400 t19357)
(.stop 191 t19400 t19359))
(.right false 600250000000000000000000000
(.stop 255 t19400 t19356)
(.stop 319 t19400 t19358))))
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.right true 131250000000000000000000000
(.stop 159 t19418 t19357)
(.stop 159 t19418 t19356))
(.right true 131250000000000000000000000
(.stop 159 t19419 t19357)
(.stop 191 t19419 t19356)))
(.right true 131250000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t19418 t19359)
(.stop 191 t19419 t19359))
(.left true 767670898437500000000000000
(.stop 191 t19418 t19358)
(.stop 319 t19419 t19358))))
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t19413 t19357)
(.stop 255 t19415 t19357))
(.left true 767670898437500000000000000
(.stop 191 t19413 t19356)
(.left false 843750000000000000000000000
(.stop 159 t19424 t19356)
(.stop 191 t19425 t19356))))
(.right true 131250000000000000000000000
(.left true 767670898437500000000000000
(.stop 191 t19413 t19359)
(.stop 319 t19415 t19359))
(.left true 767670898437500000000000000
(.stop 255 t19413 t19358)
(.left false 843750000000000000000000000
(.stop 191 t19424 t19358)
(.stop 191 t19425 t19358))))))))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t19426 t19347)
(.left true 524433593750000000000000000
(.stop 95 t19430 t19347)
(.stop 95 t19431 t19347)))
(.left false 937500000000000000000000000
(.right false 428750000000000000000000000
(.stop 127 t19426 t19350)
(.stop 127 t19426 t19351))
(.right false 428750000000000000000000000
(.stop 127 t19427 t19350)
(.stop 127 t19427 t19351))))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t19560 t19310)
(.left false 937500000000000000000000000
(.stop 127 t19429 t19310)
(.stop 127 t19431 t19310)))
(.left true 524433593750000000000000000
(.stop 127 t19560 t19311)
(.left false 937500000000000000000000000
(.stop 127 t19429 t19311)
(.stop 127 t19431 t19311)))))
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.stop 127 t19432 t19558)
(.stop 127 t19432 t19559))
(.right false 428750000000000000000000000
(.stop 127 t19432 t19350)
(.stop 127 t19432 t19351)))
(.right true 61250000000000000000000000
(.right false 428750000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t19433 t19558)
(.left true 767670898437500000000000000
(.stop 95 t19434 t19558)
(.stop 127 t19435 t19558)))
(.left false 906250000000000000000000000
(.stop 127 t19433 t19559)
(.left true 767670898437500000000000000
(.stop 95 t19434 t19559)
(.stop 127 t19435 t19559))))
(.right false 428750000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t19458 t19350)
(.left false 906250000000000000000000000
(.stop 127 t19438 t19350)
(.stop 127 t19435 t19350)))
(.left true 767670898437500000000000000
(.stop 159 t19458 t19351)
(.left false 906250000000000000000000000
(.stop 127 t19438 t19351)
(.stop 127 t19435 t19351))))))
(.right true 61250000000000000000000000
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.stop 127 t19452 t19558)
(.stop 159 t19452 t19559))
(.right false 428750000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t19443 t19558)
(.right true 32812500000000000000000000
(.stop 127 t19444 t19566)
(.stop 127 t19444 t19565)))
(.left true 767670898437500000000000000
(.stop 127 t19447 t19558)
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t19448 t19566)
(.stop 127 t19449 t19566))
(.stop 127 t19453 t19565))))
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t19443 t19559)
(.right true 32812500000000000000000000
(.stop 127 t19444 t19568)
(.stop 127 t19444 t19567)))
(.left true 767670898437500000000000000
(.stop 127 t19447 t19559)
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t19448 t19568)
(.stop 127 t19449 t19568))
(.stop 127 t19453 t19567))))))
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.stop 127 t19452 t19350)
(.stop 159 t19452 t19351))
(.right false 428750000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t19443 t19350)
(.stop 159 t19444 t19350))
(.left true 767670898437500000000000000
(.stop 127 t19447 t19350)
(.right true 85312500000000000000000000
(.stop 127 t19453 t19562)
(.stop 127 t19453 t19561))))
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t19443 t19351)
(.stop 159 t19444 t19351))
(.left true 767670898437500000000000000
(.stop 127 t19447 t19351)
(.right true 85312500000000000000000000
(.stop 127 t19453 t19564)
(.stop 127 t19453 t19563))))))))
(.right false 428750000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 131250000000000000000000000
(.stop 159 t19432 t19553)
(.stop 191 t19432 t19552))
(.left true 767670898437500000000000000
(.right true 131250000000000000000000000
(.stop 159 t19458 t19553)
(.stop 191 t19458 t19552))
(.right true 131250000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t19438 t19553)
(.stop 159 t19435 t19553))
(.left false 906250000000000000000000000
(.stop 159 t19438 t19552)
(.stop 191 t19435 t19552)))))
(.left true 714277343750000000000000000
(.right true 131250000000000000000000000
(.stop 159 t19452 t19553)
(.stop 191 t19452 t19552))
(.right true 131250000000000000000000000
(.left true 767670898437500000000000000
(.stop 255 t19463 t19553)
(.left false 968750000000000000000000000
(.stop 191 t19444 t19553)
(.stop 255 t19453 t19553)))
(.left true 767670898437500000000000000
(.stop 255 t19463 t19552)
(.left false 968750000000000000000000000
(.stop 191 t19444 t19552)
(.stop 255 t19453 t19552))))))
(.left true 714277343750000000000000000
(.left false 937500000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t19432 t19555)
(.stop 255 t19432 t19554))
(.right true 131250000000000000000000000
(.stop 191 t19452 t19555)
(.stop 191 t19452 t19554)))
(.left false 937500000000000000000000000
(.right true 131250000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t19458 t19555)
(.left false 906250000000000000000000000
(.stop 159 t19438 t19555)
(.stop 159 t19435 t19555)))
(.left true 767670898437500000000000000
(.stop 255 t19458 t19554)
(.left false 906250000000000000000000000
(.stop 191 t19438 t19554)
(.stop 191 t19435 t19554))))
(.right true 131250000000000000000000000
(.left true 767670898437500000000000000
(.stop 191 t19463 t19555)
(.left false 968750000000000000000000000
(.stop 191 t19444 t19555)
(.stop 191 t19453 t19555)))
(.left true 767670898437500000000000000
(.stop 255 t19463 t19554)
(.left false 968750000000000000000000000
(.stop 191 t19444 t19554)
(.stop 255 t19453 t19554)))))))))
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t19426 t19340)
(.stop 127 t19427 t19340))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t19428 t19339)
(.stop 127 t19429 t19339))
(.stop 191 t19427 t19339)))
(.left true 524433593750000000000000000
(.right true 131250000000000000000000000
(.stop 127 t19560 t19395)
(.stop 159 t19560 t19394))
(.right true 131250000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t19429 t19395)
(.stop 159 t19431 t19395))
(.left false 937500000000000000000000000
(.stop 191 t19429 t19394)
(.stop 159 t19431 t19394)))))
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.right true 61250000000000000000000000
(.left true 714277343750000000000000000
(.right true 32812500000000000000000000
(.stop 95 t19432 t19570)
(.stop 127 t19432 t19569))
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t19437 t19340)
(.stop 127 t19438 t19340))
(.left true 767670898437500000000000000
(.stop 127 t19434 t19340)
(.right false 600250000000000000000000000
(.stop 127 t19435 t19571)
(.stop 127 t19435 t19572)))))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.stop 127 t19432 t19362)
(.stop 127 t19432 t19363))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t19458 t19362)
(.left false 906250000000000000000000000
(.stop 127 t19438 t19362)
(.stop 127 t19435 t19362)))
(.left true 767670898437500000000000000
(.stop 159 t19458 t19363)
(.left false 906250000000000000000000000
(.stop 127 t19438 t19363)
(.stop 159 t19435 t19363))))))
(.right true 61250000000000000000000000
(.left true 714277343750000000000000000
(.right true 32812500000000000000000000
(.stop 127 t19452 t19570)
(.stop 127 t19452 t19569))
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.right true 32812500000000000000000000
(.stop 95 t19443 t19570)
(.stop 127 t19443 t19569))
(.right true 32812500000000000000000000
(.stop 159 t19444 t19570)
(.right false 600250000000000000000000000
(.stop 127 t19444 t19573)
(.stop 127 t19444 t19574))))
(.left true 767670898437500000000000000
(.right true 32812500000000000000000000
(.stop 127 t19447 t19570)
(.stop 127 t19447 t19569))
(.right true 32812500000000000000000000
(.right false 600250000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t19448 t19575)
(.stop 127 t19449 t19575))
(.left false 984375000000000000000000000
(.stop 127 t19448 t19576)
(.stop 127 t19449 t19576)))
(.right false 600250000000000000000000000
(.stop 127 t19453 t19573)
(.stop 127 t19453 t19574))))))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.stop 159 t19452 t19362)
(.stop 159 t19452 t19363))
(.right false 600250000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t19443 t19362)
(.stop 159 t19444 t19362))
(.left true 767670898437500000000000000
(.stop 127 t19447 t19362)
(.stop 191 t19453 t19362)))
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t19443 t19363)
(.stop 159 t19444 t19363))
(.left true 767670898437500000000000000
(.stop 127 t19447 t19363)
(.stop 159 t19453 t19363)))))))
(.left true 714277343750000000000000000
(.left false 937500000000000000000000000
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.stop 191 t19432 t19357)
(.stop 191 t19432 t19359))
(.right false 600250000000000000000000000
(.stop 255 t19432 t19356)
(.stop 255 t19432 t19358)))
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.stop 191 t19452 t19357)
(.stop 191 t19452 t19359))
(.right false 600250000000000000000000000
(.stop 255 t19452 t19356)
(.stop 255 t19452 t19358))))
(.left false 937500000000000000000000000
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.stop 191 t19458 t19357)
(.left false 906250000000000000000000000
(.stop 159 t19438 t19357)
(.stop 191 t19435 t19357)))
(.left true 767670898437500000000000000
(.stop 191 t19458 t19359)
(.left false 906250000000000000000000000
(.stop 159 t19438 t19359)
(.stop 191 t19435 t19359))))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.stop 255 t19458 t19356)
(.left false 906250000000000000000000000
(.stop 191 t19438 t19356)
(.stop 191 t19435 t19356)))
(.left true 767670898437500000000000000
(.stop 255 t19458 t19358)
(.left false 906250000000000000000000000
(.stop 191 t19438 t19358)
(.stop 255 t19435 t19358)))))
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.stop 191 t19463 t19357)
(.left false 968750000000000000000000000
(.stop 191 t19444 t19357)
(.stop 191 t19453 t19357)))
(.left true 767670898437500000000000000
(.stop 191 t19463 t19359)
(.left false 968750000000000000000000000
(.stop 191 t19444 t19359)
(.stop 191 t19453 t19359))))
(.right false 600250000000000000000000000
(.left true 767670898437500000000000000
(.stop 255 t19463 t19356)
(.left false 968750000000000000000000000
(.stop 255 t19444 t19356)
(.stop 255 t19453 t19356)))
(.left true 767670898437500000000000000
(.stop 255 t19463 t19358)
(.left false 968750000000000000000000000
(.stop 255 t19444 t19358)
(.stop 255 t19453 t19358)))))))))))
(.left false 875000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 127 t19468 t19347)
(.right false 428750000000000000000000000
(.stop 127 t19468 t19350)
(.stop 127 t19468 t19351)))
(.right false 428750000000000000000000000
(.left true 881577148437500000000000000
(.stop 159 t19477 t19310)
(.stop 127 t19478 t19310))
(.left true 881577148437500000000000000
(.left false 781250000000000000000000000
(.stop 127 t19577 t19311)
(.stop 127 t19578 t19311))
(.stop 159 t19478 t19311))))
(.right true 105000000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t19469 t19381)
(.stop 127 t19469 t19382))
(.right false 428750000000000000000000000
(.stop 127 t19469 t19310)
(.stop 159 t19469 t19311))))
(.right true 105000000000000000000000000
(.left true 942089843750000000000000000
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t19470 t19347)
(.left true 881577148437500000000000000
(.stop 95 t19472 t19347)
(.stop 95 t19473 t19347)))
(.right false 428750000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t19581 t19350)
(.stop 127 t19582 t19350))
(.left true 881577148437500000000000000
(.stop 127 t19581 t19351)
(.stop 127 t19582 t19351))))
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t19475 t19347)
(.stop 95 t19476 t19347))
(.right false 428750000000000000000000000
(.stop 191 t19474 t19350)
(.left false 843750000000000000000000000
(.stop 95 t19475 t19351)
(.stop 127 t19476 t19351)))))
(.left true 942089843750000000000000000
(.right false 428750000000000000000000000
(.left true 881577148437500000000000000
(.left false 843750000000000000000000000
(.stop 127 t19479 t19310)
(.stop 159 t19472 t19310))
(.left false 843750000000000000000000000
(.stop 127 t19480 t19310)
(.stop 159 t19473 t19310)))
(.left true 881577148437500000000000000
(.left false 843750000000000000000000000
(.stop 159 t19479 t19311)
(.right true 131250000000000000000000000
(.stop 159 t19472 t19555)
(.stop 159 t19472 t19554)))
(.left false 843750000000000000000000000
(.stop 159 t19480 t19311)
(.stop 159 t19473 t19311))))
(.right false 428750000000000000000000000
(.left true 1004975585937500000000000000
(.stop 159 t19481 t19310)
(.stop 95 t19482 t19310))
(.left true 1004975585937500000000000000
(.left false 843750000000000000000000000
(.stop 127 t19579 t19311)
(.stop 127 t19580 t19311))
(.stop 127 t19482 t19311))))))
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right true 61250000000000000000000000
(.stop 127 t19468 t19340)
(.left true 881577148437500000000000000
(.right false 600250000000000000000000000
(.stop 127 t19477 t19362)
(.stop 127 t19477 t19363))
(.stop 159 t19478 t19339)))
(.right true 61250000000000000000000000
(.stop 95 t19469 t19340)
(.stop 191 t19469 t19339)))
(.left true 942089843750000000000000000
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t19470 t19340)
(.left true 881577148437500000000000000
(.stop 95 t19472 t19340)
(.stop 95 t19473 t19340)))
(.left true 881577148437500000000000000
(.right false 600250000000000000000000000
(.stop 159 t19581 t19362)
(.stop 159 t19581 t19363))
(.right false 600250000000000000000000000
(.stop 159 t19582 t19362)
(.stop 159 t19582 t19363))))
(.right true 61250000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t19475 t19340)
(.stop 95 t19476 t19340))
(.left false 843750000000000000000000000
(.stop 127 t19475 t19339)
(.left true 1004975585937500000000000000
(.stop 127 t19580 t19339)
(.stop 95 t19587 t19339))))))
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.left false 781250000000000000000000000
(.stop 127 t19577 t19341)
(.stop 159 t19578 t19341))
(.left false 781250000000000000000000000
(.stop 127 t19583 t19341)
(.stop 127 t19584 t19341)))
(.left true 881577148437500000000000000
(.left false 781250000000000000000000000
(.stop 159 t19577 t19342)
(.stop 191 t19578 t19342))
(.left false 781250000000000000000000000
(.stop 127 t19583 t19342)
(.stop 159 t19584 t19342))))
(.right false 600250000000000000000000000
(.left true 1004975585937500000000000000
(.stop 127 t19585 t19341)
(.stop 95 t19586 t19341))
(.left true 1004975585937500000000000000
(.stop 159 t19585 t19342)
(.stop 95 t19586 t19342))))
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.right true 131250000000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t19479 t19357)
(.stop 159 t19472 t19357))
(.left false 843750000000000000000000000
(.stop 159 t19479 t19356)
(.stop 159 t19472 t19356)))
(.left false 843750000000000000000000000
(.stop 159 t19480 t19341)
(.right true 131250000000000000000000000
(.stop 159 t19473 t19357)
(.stop 159 t19473 t19356))))
(.left true 881577148437500000000000000
(.right true 131250000000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t19479 t19359)
(.stop 159 t19472 t19359))
(.left false 843750000000000000000000000
(.stop 159 t19479 t19358)
(.stop 191 t19472 t19358)))
(.left false 843750000000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t19480 t19359)
(.stop 159 t19480 t19358))
(.right true 131250000000000000000000000
(.stop 159 t19473 t19359)
(.stop 159 t19473 t19358)))))
(.right false 600250000000000000000000000
(.left true 1004975585937500000000000000
(.left false 843750000000000000000000000
(.stop 127 t19579 t19341)
(.stop 159 t19580 t19341))
(.stop 127 t19482 t19341))
(.left true 1004975585937500000000000000
(.left false 843750000000000000000000000
(.stop 127 t19579 t19342)
(.stop 159 t19580 t19342))
(.stop 127 t19482 t19342)))))))
(.right false 514500000000000000000000000
(.left false 812500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 127 t19486 t19157)
(.stop 47 t19487 t19157))
(.left true 1207871093750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t19484 t19160)
(.right false 428750000000000000000000000
(.stop 95 t19484 t19310)
(.stop 95 t19484 t19311)))
(.stop 63 t19485 t19157)))
(.left false 812500000000000000000000000
(.left true 1207871093750000000000000000
(.right true 105000000000000000000000000
(.stop 63 t19486 t19162)
(.stop 95 t19486 t19161))
(.stop 47 t19487 t19158))
(.left true 1207871093750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t19484 t19162)
(.stop 127 t19484 t19161))
(.stop 63 t19485 t19158)))))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.stop 159 t19491 t19347)
(.stop 127 t19494 t19347))
(.left true 881577148437500000000000000
(.right false 428750000000000000000000000
(.stop 127 t19489 t19558)
(.stop 127 t19489 t19559))
(.right false 428750000000000000000000000
(.stop 127 t19490 t19558)
(.stop 127 t19490 t19559))))
(.right false 428750000000000000000000000
(.left false 906250000000000000000000000
(.stop 191 t19488 t19350)
(.left true 881577148437500000000000000
(.stop 127 t19489 t19350)
(.stop 127 t19490 t19350)))
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t19491 t19351)
(.stop 127 t19494 t19351))
(.left true 881577148437500000000000000
(.stop 159 t19489 t19351)
(.stop 127 t19490 t19351)))))
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 1004975585937500000000000000
(.stop 95 t19498 t19347)
(.stop 95 t19499 t19347))
(.left true 1004975585937500000000000000
(.stop 127 t19496 t19347)
(.stop 95 t19497 t19347)))
(.right false 428750000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t19495 t19350)
(.left true 1004975585937500000000000000
(.stop 127 t19496 t19350)
(.stop 95 t19497 t19350)))
(.left false 906250000000000000000000000
(.stop 127 t19495 t19351)
(.left true 1004975585937500000000000000
(.stop 127 t19496 t19351)
(.stop 95 t19497 t19351))))))
(.left true 942089843750000000000000000
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.right false 428750000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t19500 t19566)
(.stop 127 t19500 t19565))
(.right true 32812500000000000000000000
(.stop 127 t19500 t19568)
(.stop 127 t19500 t19567)))
(.right false 428750000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t19501 t19566)
(.stop 127 t19501 t19565))
(.right true 32812500000000000000000000
(.stop 127 t19501 t19568)
(.stop 127 t19501 t19567))))
(.left true 881577148437500000000000000
(.right false 428750000000000000000000000
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t19502 t19566)
(.left true 852210693359375000000000000
(.stop 127 t19503 t19566)
(.stop 127 t19504 t19566)))
(.left false 984375000000000000000000000
(.stop 127 t19502 t19565)
(.left true 852210693359375000000000000
(.stop 127 t19503 t19565)
(.stop 127 t19504 t19565))))
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t19502 t19568)
(.left true 852210693359375000000000000
(.stop 127 t19503 t19568)
(.stop 127 t19504 t19568)))
(.left false 984375000000000000000000000
(.stop 127 t19502 t19567)
(.stop 159 t19520 t19567))))
(.right false 428750000000000000000000000
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t19509 t19566)
(.left true 911536865234375000000000000
(.stop 127 t19510 t19566)
(.stop 127 t19511 t19566)))
(.left false 984375000000000000000000000
(.stop 127 t19509 t19565)
(.left true 911536865234375000000000000
(.stop 127 t19510 t19565)
(.stop 127 t19511 t19565))))
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t19509 t19568)
(.left true 911536865234375000000000000
(.stop 127 t19510 t19568)
(.stop 127 t19511 t19568)))
(.left false 984375000000000000000000000
(.stop 127 t19509 t19567)
(.stop 159 t19514 t19567))))))
(.right false 428750000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.right true 85312500000000000000000000
(.stop 127 t19500 t19562)
(.stop 159 t19500 t19561))
(.right true 85312500000000000000000000
(.stop 127 t19501 t19562)
(.stop 159 t19501 t19561)))
(.left true 881577148437500000000000000
(.right true 85312500000000000000000000
(.left true 852210693359375000000000000
(.stop 127 t19595 t19562)
(.stop 159 t19596 t19562))
(.stop 191 t19521 t19561))
(.right true 85312500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t19509 t19562)
(.stop 159 t19514 t19562))
(.stop 191 t19539 t19561))))
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.right true 85312500000000000000000000
(.stop 127 t19500 t19564)
(.stop 159 t19500 t19563))
(.right true 85312500000000000000000000
(.stop 127 t19501 t19564)
(.stop 127 t19501 t19563)))
(.left true 881577148437500000000000000
(.right true 85312500000000000000000000
(.stop 159 t19521 t19564)
(.stop 159 t19521 t19563))
(.right true 85312500000000000000000000
(.stop 159 t19539 t19564)
(.stop 159 t19539 t19563))))))
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 1004975585937500000000000000
(.right false 428750000000000000000000000
(.stop 127 t19515 t19558)
(.stop 127 t19515 t19559))
(.stop 95 t19516 t19347))
(.left true 1004975585937500000000000000
(.right false 428750000000000000000000000
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t19517 t19566)
(.stop 127 t19518 t19566))
(.left false 984375000000000000000000000
(.stop 127 t19517 t19565)
(.stop 127 t19518 t19565)))
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t19517 t19568)
(.stop 127 t19518 t19568))
(.stop 159 t19532 t19567)))
(.right false 428750000000000000000000000
(.stop 95 t19519 t19558)
(.stop 127 t19519 t19559))))
(.right false 428750000000000000000000000
(.left false 968750000000000000000000000
(.left true 1004975585937500000000000000
(.stop 127 t19515 t19350)
(.stop 95 t19516 t19350))
(.left true 1004975585937500000000000000
(.left false 984375000000000000000000000
(.stop 159 t19517 t19350)
(.right true 85312500000000000000000000
(.stop 127 t19518 t19562)
(.stop 127 t19518 t19561)))
(.stop 127 t19519 t19350)))
(.left false 968750000000000000000000000
(.left true 1004975585937500000000000000
(.stop 159 t19515 t19351)
(.stop 95 t19516 t19351))
(.left true 1004975585937500000000000000
(.right true 85312500000000000000000000
(.stop 127 t19532 t19564)
(.stop 159 t19532 t19563))
(.stop 127 t19519 t19351)))))))
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right false 428750000000000000000000000
(.left true 881577148437500000000000000
(.left false 906250000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t19491 t19553)
(.stop 159 t19491 t19552))
(.right true 131250000000000000000000000
(.stop 191 t19489 t19553)
(.stop 255 t19489 t19552)))
(.left false 906250000000000000000000000
(.stop 255 t19494 t19310)
(.right true 131250000000000000000000000
(.stop 159 t19490 t19553)
(.stop 191 t19490 t19552))))
(.left true 881577148437500000000000000
(.right true 131250000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t19491 t19555)
(.stop 191 t19489 t19555))
(.left false 906250000000000000000000000
(.stop 191 t19491 t19554)
(.stop 255 t19489 t19554)))
(.left false 906250000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t19494 t19555)
(.stop 159 t19494 t19554))
(.right true 131250000000000000000000000
(.stop 191 t19490 t19555)
(.stop 191 t19490 t19554)))))
(.right false 428750000000000000000000000
(.left true 1004975585937500000000000000
(.left false 906250000000000000000000000
(.stop 127 t19498 t19310)
(.stop 191 t19496 t19310))
(.stop 159 t19588 t19310))
(.left true 1004975585937500000000000000
(.left false 906250000000000000000000000
(.stop 159 t19498 t19311)
(.right true 131250000000000000000000000
(.stop 159 t19496 t19555)
(.stop 159 t19496 t19554)))
(.left false 906250000000000000000000000
(.stop 95 t19499 t19311)
(.stop 127 t19497 t19311)))))
(.left true 942089843750000000000000000
(.right false 428750000000000000000000000
(.left true 881577148437500000000000000
(.left false 968750000000000000000000000
(.right true 131250000000000000000000000
(.right false 385875000000000000000000000
(.stop 159 t19500 t19591)
(.stop 159 t19500 t19592))
(.right false 385875000000000000000000000
(.stop 159 t19500 t19589)
(.stop 191 t19500 t19590)))
(.right true 131250000000000000000000000
(.right false 385875000000000000000000000
(.stop 191 t19521 t19591)
(.stop 191 t19521 t19592))
(.right false 385875000000000000000000000
(.stop 191 t19521 t19589)
(.stop 191 t19521 t19590))))
(.left false 968750000000000000000000000
(.right true 131250000000000000000000000
(.right false 385875000000000000000000000
(.stop 159 t19501 t19591)
(.stop 159 t19501 t19592))
(.stop 255 t19501 t19552))
(.right true 131250000000000000000000000
(.right false 385875000000000000000000000
(.stop 191 t19539 t19591)
(.stop 191 t19539 t19592))
(.right false 385875000000000000000000000
(.stop 159 t19539 t19589)
(.stop 191 t19539 t19590)))))
(.right true 131250000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.stop 319 t19500 t19555)
(.stop 255 t19501 t19555))
(.left true 881577148437500000000000000
(.right true 120312500000000000000000000
(.stop 159 t19521 t19594)
(.stop 191 t19521 t19593))
(.right true 120312500000000000000000000
(.stop 159 t19539 t19594)
(.stop 191 t19539 t19593))))
(.left true 881577148437500000000000000
(.left false 968750000000000000000000000
(.stop 255 t19500 t19554)
(.stop 319 t19521 t19554))
(.left false 968750000000000000000000000
(.stop 255 t19501 t19554)
(.stop 255 t19539 t19554)))))
(.right false 428750000000000000000000000
(.left false 968750000000000000000000000
(.left true 1004975585937500000000000000
(.right true 131250000000000000000000000
(.stop 159 t19515 t19553)
(.stop 191 t19515 t19552))
(.stop 127 t19516 t19310))
(.left true 1004975585937500000000000000
(.right true 131250000000000000000000000
(.right false 385875000000000000000000000
(.stop 159 t19532 t19591)
(.stop 159 t19532 t19592))
(.stop 319 t19532 t19552))
(.stop 255 t19519 t19310)))
(.left true 1004975585937500000000000000
(.left false 968750000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t19515 t19555)
(.stop 191 t19515 t19554))
(.right true 131250000000000000000000000
(.stop 255 t19532 t19555)
(.stop 255 t19532 t19554)))
(.left false 968750000000000000000000000
(.stop 159 t19516 t19311)
(.right true 131250000000000000000000000
(.stop 127 t19519 t19555)
(.stop 159 t19519 t19554))))))))
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t19491 t19340)
(.stop 127 t19494 t19340))
(.left true 881577148437500000000000000
(.right false 600250000000000000000000000
(.stop 127 t19489 t19571)
(.stop 127 t19489 t19572))
(.right false 600250000000000000000000000
(.stop 127 t19490 t19571)
(.stop 127 t19490 t19572))))
(.right false 600250000000000000000000000
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t19491 t19362)
(.stop 127 t19494 t19362))
(.left true 881577148437500000000000000
(.stop 159 t19489 t19362)
(.stop 127 t19490 t19362)))
(.left true 881577148437500000000000000
(.left false 906250000000000000000000000
(.stop 127 t19491 t19363)
(.stop 159 t19489 t19363))
(.left false 906250000000000000000000000
(.stop 127 t19494 t19363)
(.stop 127 t19490 t19363)))))
(.right true 61250000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t19495 t19340)
(.left true 1004975585937500000000000000
(.stop 127 t19496 t19340)
(.stop 95 t19497 t19340)))
(.left false 906250000000000000000000000
(.left true 1004975585937500000000000000
(.stop 127 t19498 t19339)
(.stop 95 t19499 t19339))
(.left true 1004975585937500000000000000
(.right false 600250000000000000000000000
(.stop 127 t19496 t19362)
(.stop 127 t19496 t19363))
(.stop 127 t19497 t19339)))))
(.left true 942089843750000000000000000
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t19500 t19575)
(.stop 127 t19500 t19573))
(.right true 32812500000000000000000000
(.stop 127 t19500 t19576)
(.stop 127 t19500 t19574)))
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.stop 127 t19501 t19575)
(.stop 127 t19501 t19573))
(.right true 32812500000000000000000000
(.stop 127 t19501 t19576)
(.stop 127 t19501 t19574))))
(.left true 881577148437500000000000000
(.right true 32812500000000000000000000
(.right false 600250000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t19502 t19575)
(.left true 852210693359375000000000000
(.stop 127 t19503 t19575)
(.stop 127 t19504 t19575)))
(.left false 984375000000000000000000000
(.stop 127 t19502 t19576)
(.left true 852210693359375000000000000
(.stop 127 t19503 t19576)
(.stop 127 t19504 t19576))))
(.right false 600250000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t19502 t19573)
(.stop 127 t19520 t19573))
(.left true 852210693359375000000000000
(.stop 127 t19595 t19574)
(.stop 127 t19596 t19574))))
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t19509 t19575)
(.left true 911536865234375000000000000
(.stop 127 t19510 t19575)
(.stop 127 t19511 t19575)))
(.left false 984375000000000000000000000
(.stop 127 t19509 t19573)
(.stop 127 t19514 t19573)))
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t19509 t19576)
(.left true 911536865234375000000000000
(.stop 127 t19510 t19576)
(.stop 127 t19511 t19576)))
(.left false 984375000000000000000000000
(.stop 127 t19509 t19574)
(.stop 127 t19514 t19574))))))
(.left false 968750000000000000000000000
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.right true 85312500000000000000000000
(.stop 127 t19500 t19598)
(.stop 127 t19500 t19597))
(.right true 85312500000000000000000000
(.stop 127 t19501 t19598)
(.stop 127 t19501 t19597)))
(.left true 881577148437500000000000000
(.right true 85312500000000000000000000
(.stop 127 t19500 t19600)
(.stop 127 t19500 t19599))
(.stop 191 t19501 t19363)))
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.right true 85312500000000000000000000
(.stop 159 t19521 t19598)
(.stop 159 t19521 t19597))
(.right true 85312500000000000000000000
(.stop 159 t19539 t19598)
(.stop 159 t19539 t19597)))
(.left true 881577148437500000000000000
(.right true 85312500000000000000000000
(.stop 127 t19521 t19600)
(.stop 127 t19521 t19599))
(.right true 85312500000000000000000000
(.stop 127 t19539 t19600)
(.stop 127 t19539 t19599))))))
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.left true 1004975585937500000000000000
(.right false 600250000000000000000000000
(.stop 127 t19515 t19571)
(.stop 127 t19515 t19572))
(.stop 95 t19516 t19340))
(.left true 1004975585937500000000000000
(.right false 600250000000000000000000000
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t19517 t19575)
(.stop 127 t19518 t19575))
(.stop 127 t19532 t19573))
(.right true 32812500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t19517 t19576)
(.stop 127 t19518 t19576))
(.stop 127 t19532 t19574)))
(.right false 600250000000000000000000000
(.stop 127 t19519 t19571)
(.stop 127 t19519 t19572))))
(.left false 968750000000000000000000000
(.left true 1004975585937500000000000000
(.right false 600250000000000000000000000
(.stop 159 t19515 t19362)
(.stop 159 t19515 t19363))
(.stop 159 t19516 t19339))
(.left true 1004975585937500000000000000
(.right false 600250000000000000000000000
(.right true 85312500000000000000000000
(.stop 127 t19532 t19598)
(.stop 127 t19532 t19597))
(.right true 85312500000000000000000000
(.stop 127 t19532 t19600)
(.stop 127 t19532 t19599)))
(.right false 600250000000000000000000000
(.stop 127 t19519 t19362)
(.stop 127 t19519 t19363)))))))
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.left true 881577148437500000000000000
(.left false 906250000000000000000000000
(.stop 159 t19491 t19357)
(.stop 191 t19489 t19357))
(.left false 906250000000000000000000000
(.stop 159 t19494 t19357)
(.stop 191 t19490 t19357)))
(.left true 881577148437500000000000000
(.left false 906250000000000000000000000
(.stop 191 t19491 t19356)
(.stop 255 t19489 t19356))
(.left false 906250000000000000000000000
(.stop 191 t19494 t19356)
(.stop 191 t19490 t19356))))
(.right true 131250000000000000000000000
(.left true 881577148437500000000000000
(.left false 906250000000000000000000000
(.stop 159 t19491 t19359)
(.stop 191 t19489 t19359))
(.left false 906250000000000000000000000
(.stop 159 t19494 t19359)
(.stop 191 t19490 t19359)))
(.left true 881577148437500000000000000
(.left false 906250000000000000000000000
(.stop 191 t19491 t19358)
(.stop 255 t19489 t19358))
(.left false 906250000000000000000000000
(.stop 191 t19494 t19358)
(.stop 191 t19490 t19358)))))
(.right false 600250000000000000000000000
(.left true 1004975585937500000000000000
(.left false 906250000000000000000000000
(.stop 159 t19498 t19341)
(.right true 131250000000000000000000000
(.stop 159 t19496 t19357)
(.stop 159 t19496 t19356)))
(.left false 906250000000000000000000000
(.stop 127 t19499 t19341)
(.stop 127 t19497 t19341)))
(.left true 1004975585937500000000000000
(.left false 906250000000000000000000000
(.stop 319 t19498 t19342)
(.right true 131250000000000000000000000
(.stop 159 t19496 t19359)
(.stop 159 t19496 t19358)))
(.left false 906250000000000000000000000
(.stop 127 t19499 t19342)
(.stop 127 t19497 t19342)))))
(.left true 942089843750000000000000000
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.left false 968750000000000000000000000
(.stop 255 t19500 t19357)
(.stop 319 t19521 t19357))
(.left false 968750000000000000000000000
(.stop 191 t19501 t19357)
(.stop 255 t19539 t19357)))
(.left true 881577148437500000000000000
(.left false 968750000000000000000000000
(.stop 255 t19500 t19359)
(.stop 255 t19521 t19359))
(.left false 968750000000000000000000000
(.stop 191 t19501 t19359)
(.stop 255 t19539 t19359))))
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.left false 968750000000000000000000000
(.stop 255 t19500 t19356)
(.stop 255 t19521 t19356))
(.left false 968750000000000000000000000
(.stop 255 t19501 t19356)
(.stop 255 t19539 t19356)))
(.left true 881577148437500000000000000
(.left false 968750000000000000000000000
(.stop 255 t19500 t19358)
(.stop 255 t19521 t19358))
(.left false 968750000000000000000000000
(.stop 255 t19501 t19358)
(.stop 255 t19539 t19358)))))
(.right false 600250000000000000000000000
(.left true 1004975585937500000000000000
(.left false 968750000000000000000000000
(.right true 131250000000000000000000000
(.stop 159 t19515 t19357)
(.stop 191 t19515 t19356))
(.right true 131250000000000000000000000
(.stop 191 t19532 t19357)
(.stop 191 t19532 t19356)))
(.left false 968750000000000000000000000
(.stop 159 t19516 t19341)
(.right true 131250000000000000000000000
(.stop 159 t19519 t19357)
(.stop 159 t19519 t19356))))
(.left true 1004975585937500000000000000
(.right true 131250000000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t19515 t19359)
(.stop 191 t19532 t19359))
(.left false 968750000000000000000000000
(.stop 191 t19515 t19358)
(.stop 191 t19532 t19358)))
(.left false 968750000000000000000000000
(.stop 159 t19516 t19342)
(.right true 131250000000000000000000000
(.stop 159 t19519 t19359)
(.stop 159 t19519 t19358)))))))))
(.right false 514500000000000000000000000
(.left false 937500000000000000000000000
(.left true 1207871093750000000000000000
(.right true 105000000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t19547 t19160)
(.right true 61250000000000000000000000
(.stop 95 t19548 t19347)
(.stop 95 t19548 t19345)))
(.right false 428750000000000000000000000
(.stop 127 t19542 t19310)
(.stop 127 t19542 t19311)))
(.stop 95 t19543 t19157))
(.left true 1207871093750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t19544 t19347)
(.stop 127 t19545 t19347))
(.left false 968750000000000000000000000
(.stop 127 t19544 t19345)
(.right false 428750000000000000000000000
(.stop 95 t19545 t19350)
(.stop 127 t19545 t19351))))
(.right false 428750000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t19544 t19310)
(.stop 127 t19545 t19310))
(.left false 968750000000000000000000000
(.stop 127 t19544 t19311)
(.stop 159 t19545 t19311))))
(.right true 105000000000000000000000000
(.stop 95 t19546 t19160)
(.stop 95 t19546 t19159))))
(.left false 937500000000000000000000000
(.left true 1207871093750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t19542 t19340)
(.stop 127 t19542 t19339))
(.left true 1137866210937500000000000000
(.stop 159 t19601 t19161)
(.stop 95 t19602 t19161)))
(.stop 95 t19543 t19158))
(.left true 1207871093750000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t19544 t19340)
(.stop 127 t19545 t19340))
(.left false 968750000000000000000000000
(.stop 127 t19544 t19339)
(.stop 159 t19545 t19339)))
(.left false 968750000000000000000000000
(.left true 1137866210937500000000000000
(.stop 127 t19603 t19161)
(.stop 95 t19604 t19161))
(.left true 1137866210937500000000000000
(.right false 600250000000000000000000000
(.stop 127 t19549 t19341)
(.stop 127 t19549 t19342))
(.stop 95 t19550 t19161))))
(.right true 105000000000000000000000000
(.stop 95 t19546 t19162)
(.stop 95 t19546 t19161)))))))))))
(.left false 750000000000000000000000000
(.left true 2873750000000000000000000000
(.left true 2038437500000000000000000000
(.left false 625000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 31 t19605 t19151)
(.stop 23 t19606 t19151))
(.left true 1677734375000000000000000000
(.stop 47 t19605 t19247)
(.stop 23 t19606 t19247)))
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 47 t19607 t19151)
(.stop 31 t19608 t19151))
(.left true 1677734375000000000000000000
(.left false 687500000000000000000000000
(.stop 47 t19609 t19247)
(.stop 47 t19610 t19247))
(.stop 31 t19608 t19247))))
(.left false 625000000000000000000000000
(.stop 23 t19611 t19288)
(.left true 2437109375000000000000000000
(.stop 23 t19612 t19288)
(.stop 23 t19613 t19288))))
(.left true 3860937500000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t19614 t19288)
(.stop 23 t19615 t19288))
(.left false 625000000000000000000000000
(.stop 15 t19616 t19288)
(.stop 15 t19617 t19288))))
(.left true 2873750000000000000000000000
(.left true 2038437500000000000000000000
(.left false 875000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t19618 t19151)
(.stop 47 t19619 t19151))
(.stop 31 t19620 t19151))
(.left true 1677734375000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t19618 t19247)
(.right false 514500000000000000000000000
(.stop 47 t19619 t19157)
(.stop 47 t19619 t19158)))
(.stop 31 t19620 t19247)))
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t19621 t19151)
(.right false 171500000000000000000000000
(.stop 63 t19622 t19153)
(.stop 95 t19622 t19155)))
(.stop 47 t19623 t19151))
(.left true 1677734375000000000000000000
(.left false 937500000000000000000000000
(.right false 514500000000000000000000000
(.stop 63 t19621 t19157)
(.stop 63 t19621 t19158))
(.right false 514500000000000000000000000
(.left true 1511621093750000000000000000
(.stop 47 t19624 t19157)
(.stop 47 t19625 t19157))
(.left true 1511621093750000000000000000
(.stop 63 t19624 t19158)
(.stop 47 t19625 t19158))))
(.left false 937500000000000000000000000
(.stop 31 t19626 t19247)
(.stop 47 t19627 t19247)))))
(.left false 875000000000000000000000000
(.left true 2437109375000000000000000000
(.stop 23 t19628 t19288)
(.stop 23 t19629 t19288))
(.left true 2437109375000000000000000000
(.stop 47 t19630 t19288)
(.stop 23 t19631 t19288))))
(.left false 875000000000000000000000000
(.left true 3860937500000000000000000000
(.stop 23 t19632 t19288)
(.stop 15 t19633 t19288))
(.left true 3860937500000000000000000000
(.left true 3348359375000000000000000000
(.stop 23 t19634 t19288)
(.stop 15 t19635 t19288))
(.left true 4411484375000000000000000000
(.stop 15 t19636 t19288)
(.stop 11 t19637 t19288))))))))

theorem tree01_ok : Route.test 92 359 60478495700374 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1355000000000000000000000000
(.left false 250000000000000000000000000
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 125000000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t19233 t19638)
(.stop 63 t19234 t19638))
(.left true 215937500000000000000000000
(.stop 95 t19235 t19638)
(.left true 310859375000000000000000000
(.stop 63 t19237 t19638)
(.stop 63 t19238 t19638))))
(.left false 125000000000000000000000000
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.stop 63 t19233 t19174)
(.stop 95 t19233 t19176))
(.right false 257250000000000000000000000
(.stop 63 t19234 t19174)
(.left true 310859375000000000000000000
(.stop 63 t19239 t19176)
(.stop 63 t19240 t19176))))
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.stop 95 t19235 t19174)
(.left false 187500000000000000000000000
(.stop 95 t19639 t19176)
(.stop 95 t19640 t19176)))
(.right false 257250000000000000000000000
(.left true 310859375000000000000000000
(.stop 63 t19237 t19174)
(.stop 63 t19238 t19174))
(.left true 310859375000000000000000000
(.stop 95 t19237 t19176)
(.stop 95 t19238 t19176))))))
(.right false 514500000000000000000000000
(.left false 125000000000000000000000000
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t19233 t19183)
(.stop 95 t19233 t19184))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t19239 t19183)
(.stop 95 t19239 t19184))
(.right false 428750000000000000000000000
(.stop 63 t19240 t19183)
(.stop 63 t19240 t19184))))
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t19639 t19183)
(.stop 95 t19640 t19183))
(.left false 187500000000000000000000000
(.stop 95 t19639 t19184)
(.stop 95 t19640 t19184)))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t19641 t19183)
(.stop 95 t19642 t19183))
(.left false 187500000000000000000000000
(.stop 95 t19641 t19184)
(.stop 95 t19642 t19184)))
(.left false 187500000000000000000000000
(.right false 428750000000000000000000000
(.stop 63 t19643 t19183)
(.stop 63 t19643 t19184))
(.right false 428750000000000000000000000
(.stop 95 t19644 t19183)
(.stop 95 t19644 t19184))))))
(.left false 125000000000000000000000000
(.left true 215937500000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t19645 t19189)
(.stop 127 t19646 t19189))
(.left true 310859375000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t19647 t19189)
(.stop 95 t19648 t19189))
(.left false 62500000000000000000000000
(.stop 95 t19649 t19189)
(.stop 95 t19650 t19189))))
(.left true 215937500000000000000000000
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.stop 95 t19639 t19194)
(.stop 95 t19639 t19195))
(.right false 600250000000000000000000000
(.stop 127 t19640 t19194)
(.stop 127 t19640 t19195)))
(.left true 310859375000000000000000000
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.stop 95 t19641 t19194)
(.stop 95 t19641 t19195))
(.right false 600250000000000000000000000
(.stop 95 t19642 t19194)
(.stop 95 t19642 t19195)))
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.stop 95 t19643 t19194)
(.stop 95 t19643 t19195))
(.right false 600250000000000000000000000
(.stop 95 t19644 t19194)
(.stop 127 t19644 t19195))))))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 125000000000000000000000000
(.right false 171500000000000000000000000
(.stop 47 t19241 t19638)
(.left true 614609375000000000000000000
(.stop 47 t19651 t19652)
(.stop 47 t19653 t19652)))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.stop 47 t19242 t19638)
(.stop 47 t19243 t19638))
(.left true 614609375000000000000000000
(.stop 63 t19242 t19652)
(.stop 47 t19243 t19652))))
(.left false 125000000000000000000000000
(.stop 47 t19244 t19654)
(.left true 1070234375000000000000000000
(.stop 47 t19249 t19654)
(.stop 31 t19250 t19654))))
(.left true 823437500000000000000000000
(.right false 514500000000000000000000000
(.left false 125000000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t19651 t19655)
(.stop 47 t19653 t19655))
(.left true 614609375000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t19656 t19655)
(.stop 95 t19657 t19655))
(.stop 63 t19243 t19655)))
(.left false 125000000000000000000000000
(.left true 614609375000000000000000000
(.left false 62500000000000000000000000
(.stop 63 t19658 t19189)
(.stop 63 t19659 t19189))
(.stop 47 t19653 t19189))
(.left true 614609375000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t19656 t19189)
(.left true 524433593750000000000000000
(.stop 95 t19660 t19189)
(.stop 63 t19661 t19189)))
(.left false 187500000000000000000000000
(.stop 47 t19662 t19189)
(.stop 63 t19663 t19189)))))
(.left false 125000000000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t19244 t19655)
(.stop 47 t19244 t19189))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t19249 t19655)
(.stop 47 t19249 t19189))
(.stop 47 t19250 t19664))))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.left false 375000000000000000000000000
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.right false 85750000000000000000000000
(.stop 63 t19251 t19171)
(.stop 95 t19251 t19172))
(.left true 310859375000000000000000000
(.right false 85750000000000000000000000
(.stop 63 t19253 t19171)
(.stop 95 t19253 t19172))
(.right false 85750000000000000000000000
(.stop 63 t19254 t19171)
(.stop 63 t19254 t19172))))
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.right false 214375000000000000000000000
(.stop 95 t19251 t19177)
(.stop 95 t19251 t19178))
(.left false 312500000000000000000000000
(.stop 95 t19665 t19176)
(.stop 127 t19666 t19176)))
(.right false 257250000000000000000000000
(.left true 310859375000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t19667 t19174)
(.stop 95 t19668 t19174))
(.left false 312500000000000000000000000
(.stop 63 t19258 t19174)
(.stop 63 t19259 t19174)))
(.left true 310859375000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t19667 t19176)
(.stop 127 t19668 t19176))
(.left false 312500000000000000000000000
(.stop 95 t19258 t19176)
(.stop 95 t19259 t19176))))))
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t19255 t19171)
(.stop 95 t19255 t19172))
(.right false 85750000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t19256 t19171)
(.stop 63 t19257 t19171))
(.left true 310859375000000000000000000
(.stop 127 t19256 t19172)
(.stop 255 t19257 t19172))))
(.right false 257250000000000000000000000
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.stop 95 t19255 t19177)
(.stop 127 t19255 t19178))
(.left true 310859375000000000000000000
(.right false 214375000000000000000000000
(.stop 95 t19256 t19177)
(.left false 437500000000000000000000000
(.stop 95 t19669 t19178)
(.stop 95 t19670 t19178)))
(.left false 437500000000000000000000000
(.stop 95 t19260 t19174)
(.right true 163750000000000000000000000
(.stop 63 t19261 t19671)
(.stop 95 t19261 t19672)))))
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t19255 t19206)
(.right false 300125000000000000000000000
(.stop 95 t19255 t19210)
(.stop 127 t19255 t19211)))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19256 t19206)
(.left false 437500000000000000000000000
(.stop 95 t19669 t19207)
(.stop 127 t19670 t19207)))
(.left false 437500000000000000000000000
(.stop 127 t19260 t19176)
(.right true 163750000000000000000000000
(.stop 95 t19261 t19206)
(.stop 127 t19261 t19207))))))))
(.right false 514500000000000000000000000
(.left false 375000000000000000000000000
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.left false 312500000000000000000000000
(.stop 127 t19665 t19183)
(.stop 127 t19666 t19183))
(.left false 312500000000000000000000000
(.stop 127 t19665 t19184)
(.stop 159 t19666 t19184)))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t19667 t19183)
(.stop 127 t19668 t19183))
(.left false 312500000000000000000000000
(.stop 127 t19667 t19184)
(.stop 159 t19668 t19184)))
(.left false 312500000000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t19258 t19183)
(.stop 95 t19258 t19184))
(.right false 428750000000000000000000000
(.stop 127 t19259 t19183)
(.left true 372558593750000000000000000
(.stop 95 t19673 t19184)
(.stop 95 t19674 t19184))))))
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19255 t19185)
(.left false 437500000000000000000000000
(.stop 127 t19675 t19186)
(.stop 127 t19676 t19186)))
(.right true 163750000000000000000000000
(.stop 95 t19255 t19187)
(.left false 437500000000000000000000000
(.stop 127 t19675 t19188)
(.stop 127 t19676 t19188))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t19669 t19185)
(.stop 127 t19669 t19186))
(.right true 163750000000000000000000000
(.stop 95 t19670 t19185)
(.stop 127 t19670 t19186)))
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19669 t19187)
(.stop 127 t19669 t19188))
(.right true 163750000000000000000000000
(.stop 95 t19670 t19187)
(.stop 159 t19670 t19188))))
(.right false 428750000000000000000000000
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t19677 t19183)
(.stop 95 t19678 t19183))
(.left true 372558593750000000000000000
(.stop 127 t19679 t19183)
(.stop 127 t19680 t19183)))
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t19677 t19184)
(.stop 95 t19678 t19184))
(.left true 372558593750000000000000000
(.stop 127 t19679 t19184)
(.stop 127 t19680 t19184)))))))
(.left false 375000000000000000000000000
(.left true 215937500000000000000000000
(.left false 312500000000000000000000000
(.right false 600250000000000000000000000
(.stop 127 t19665 t19194)
(.stop 127 t19665 t19195))
(.right false 600250000000000000000000000
(.stop 159 t19666 t19194)
(.stop 127 t19666 t19195)))
(.left true 310859375000000000000000000
(.left false 312500000000000000000000000
(.right false 600250000000000000000000000
(.stop 127 t19667 t19194)
(.stop 127 t19667 t19195))
(.right false 600250000000000000000000000
(.stop 159 t19668 t19194)
(.stop 159 t19668 t19195)))
(.left false 312500000000000000000000000
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t19681 t19194)
(.stop 95 t19682 t19194))
(.left true 372558593750000000000000000
(.stop 95 t19681 t19195)
(.stop 95 t19682 t19195)))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t19673 t19194)
(.stop 95 t19674 t19194))
(.left true 372558593750000000000000000
(.stop 95 t19673 t19195)
(.stop 127 t19674 t19195))))))
(.left true 215937500000000000000000000
(.right false 600250000000000000000000000
(.left false 437500000000000000000000000
(.stop 159 t19675 t19194)
(.stop 159 t19676 t19194))
(.left false 437500000000000000000000000
(.stop 127 t19675 t19195)
(.stop 127 t19676 t19195)))
(.left true 310859375000000000000000000
(.left false 437500000000000000000000000
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.stop 127 t19683 t19194)
(.stop 127 t19684 t19194))
(.left true 258652343750000000000000000
(.stop 127 t19683 t19195)
(.stop 127 t19684 t19195)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19670 t19221)
(.stop 159 t19670 t19222))
(.left true 258652343750000000000000000
(.stop 127 t19685 t19195)
(.stop 127 t19686 t19195))))
(.left false 437500000000000000000000000
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t19677 t19194)
(.stop 127 t19678 t19194))
(.left true 372558593750000000000000000
(.stop 127 t19677 t19195)
(.stop 127 t19678 t19195)))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t19679 t19194)
(.stop 159 t19680 t19194))
(.left true 372558593750000000000000000
(.stop 127 t19679 t19195)
(.stop 191 t19680 t19195)))))))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 375000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t19262 t19638)
(.stop 47 t19263 t19638))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.stop 63 t19262 t19174)
(.left false 312500000000000000000000000
(.stop 63 t19270 t19176)
(.stop 63 t19271 t19176)))
(.stop 63 t19263 t19652)))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.stop 63 t19264 t19171)
(.stop 95 t19264 t19172))
(.stop 63 t19267 t19638))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t19265 t19174)
(.stop 95 t19266 t19174))
(.left false 437500000000000000000000000
(.stop 95 t19265 t19176)
(.stop 127 t19266 t19176)))
(.left false 437500000000000000000000000
(.stop 63 t19268 t19652)
(.right false 257250000000000000000000000
(.stop 63 t19269 t19174)
(.stop 63 t19269 t19176))))))
(.left false 375000000000000000000000000
(.left true 1070234375000000000000000000
(.stop 47 t19278 t19654)
(.stop 31 t19279 t19654))
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.stop 47 t19280 t19638)
(.left false 437500000000000000000000000
(.stop 47 t19282 t19652)
(.stop 47 t19283 t19652)))
(.stop 47 t19281 t19654))))
(.left true 823437500000000000000000000
(.left false 375000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.left false 312500000000000000000000000
(.right false 428750000000000000000000000
(.stop 63 t19270 t19183)
(.stop 95 t19270 t19184))
(.right false 428750000000000000000000000
(.stop 95 t19271 t19183)
(.stop 95 t19271 t19184)))
(.left false 312500000000000000000000000
(.stop 63 t19272 t19655)
(.stop 63 t19273 t19655)))
(.left true 614609375000000000000000000
(.left false 312500000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.stop 95 t19687 t19194)
(.stop 95 t19687 t19195))
(.stop 95 t19688 t19189))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.stop 95 t19689 t19194)
(.stop 95 t19689 t19195))
(.right false 600250000000000000000000000
(.stop 63 t19690 t19194)
(.stop 95 t19690 t19195))))
(.left false 312500000000000000000000000
(.stop 63 t19272 t19189)
(.left true 714277343750000000000000000
(.stop 63 t19691 t19189)
(.stop 47 t19692 t19189)))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t19265 t19183)
(.left true 524433593750000000000000000
(.stop 95 t19274 t19183)
(.stop 95 t19275 t19183)))
(.left false 437500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t19693 t19184)
(.stop 95 t19694 t19184))
(.left true 524433593750000000000000000
(.stop 127 t19274 t19184)
(.stop 95 t19275 t19184))))
(.left false 437500000000000000000000000
(.right false 428750000000000000000000000
(.stop 63 t19268 t19183)
(.stop 63 t19268 t19184))
(.right false 428750000000000000000000000
(.stop 95 t19269 t19183)
(.stop 95 t19269 t19184))))
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.stop 95 t19693 t19194)
(.stop 127 t19693 t19195))
(.right false 600250000000000000000000000
(.stop 95 t19694 t19194)
(.stop 95 t19694 t19195)))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.stop 159 t19274 t19194)
(.right true 163750000000000000000000000
(.stop 95 t19274 t19230)
(.stop 127 t19274 t19231)))
(.right false 600250000000000000000000000
(.stop 95 t19275 t19194)
(.stop 127 t19275 t19195))))
(.left false 437500000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t19695 t19189)
(.stop 63 t19696 t19189))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.stop 95 t19276 t19194)
(.stop 95 t19276 t19195))
(.stop 95 t19277 t19189))))))
(.left false 375000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t19278 t19655)
(.stop 63 t19278 t19189))
(.right false 514500000000000000000000000
(.stop 31 t19279 t19655)
(.stop 47 t19279 t19189)))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 437500000000000000000000000
(.stop 47 t19282 t19655)
(.stop 63 t19283 t19655))
(.left false 437500000000000000000000000
(.stop 63 t19282 t19189)
(.stop 127 t19283 t19189)))
(.right false 514500000000000000000000000
(.stop 47 t19281 t19655)
(.stop 47 t19281 t19189))))))))
(.left true 2873750000000000000000000000
(.left false 250000000000000000000000000
(.left true 2038437500000000000000000000
(.right false 343000000000000000000000000
(.left false 125000000000000000000000000
(.stop 31 t19285 t19654)
(.stop 31 t19286 t19654))
(.left false 125000000000000000000000000
(.stop 31 t19285 t19664)
(.stop 31 t19286 t19664)))
(.right false 343000000000000000000000000
(.stop 23 t19287 t19654)
(.stop 23 t19287 t19664)))
(.left true 2038437500000000000000000000
(.left false 375000000000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t19289 t19654)
(.stop 47 t19289 t19664))
(.right false 343000000000000000000000000
(.stop 47 t19290 t19654)
(.left true 1677734375000000000000000000
(.stop 31 t19291 t19664)
(.stop 23 t19292 t19664))))
(.left false 375000000000000000000000000
(.stop 23 t19293 t19697)
(.stop 23 t19294 t19697))))
(.left false 250000000000000000000000000
(.left true 3860937500000000000000000000
(.stop 23 t19295 t19697)
(.stop 23 t19296 t19697))
(.left true 3860937500000000000000000000
(.stop 23 t19297 t19697)
(.stop 23 t19298 t19697)))))
(.left true 1355000000000000000000000000
(.left false 750000000000000000000000000
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t19299 t19171)
(.stop 127 t19299 t19172))
(.right false 85750000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t19300 t19171)
(.stop 95 t19301 t19171))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t19300 t19698)
(.stop 95 t19300 t19699))
(.right true 163750000000000000000000000
(.stop 95 t19301 t19698)
(.left false 562500000000000000000000000
(.stop 95 t19312 t19699)
(.stop 95 t19313 t19699))))))
(.right false 85750000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t19302 t19171)
(.left true 310859375000000000000000000
(.stop 95 t19306 t19171)
(.left false 687500000000000000000000000
(.stop 95 t19700 t19171)
(.stop 127 t19701 t19171))))
(.left true 215937500000000000000000000
(.stop 319 t19302 t19172)
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t19306 t19698)
(.stop 127 t19306 t19699))
(.right true 163750000000000000000000000
(.stop 95 t19307 t19698)
(.right false 128625000000000000000000000
(.stop 127 t19307 t19702)
(.left false 687500000000000000000000000
(.stop 95 t19700 t19703)
(.stop 95 t19701 t19703))))))))
(.left false 625000000000000000000000000
(.right false 257250000000000000000000000
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.stop 95 t19299 t19177)
(.stop 127 t19299 t19178))
(.left true 310859375000000000000000000
(.right false 214375000000000000000000000
(.stop 159 t19300 t19177)
(.right true 163750000000000000000000000
(.stop 63 t19300 t19208)
(.stop 95 t19300 t19209)))
(.right false 214375000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t19312 t19177)
(.stop 127 t19313 t19177))
(.left false 562500000000000000000000000
(.stop 127 t19312 t19178)
(.right true 163750000000000000000000000
(.stop 95 t19313 t19208)
(.stop 95 t19313 t19209))))))
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19299 t19206)
(.right false 300125000000000000000000000
(.stop 95 t19299 t19210)
(.stop 127 t19299 t19211)))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19300 t19206)
(.right false 300125000000000000000000000
(.stop 127 t19300 t19210)
(.stop 159 t19300 t19211)))
(.right true 163750000000000000000000000
(.stop 95 t19301 t19206)
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t19704 t19207)
(.stop 95 t19705 t19207))
(.right false 300125000000000000000000000
(.stop 127 t19313 t19210)
(.stop 127 t19313 t19211)))))))
(.right false 257250000000000000000000000
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.stop 95 t19302 t19177)
(.stop 127 t19302 t19178))
(.left true 310859375000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t19306 t19706)
(.stop 95 t19306 t19707))
(.right true 163750000000000000000000000
(.stop 95 t19306 t19208)
(.stop 127 t19306 t19209)))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19307 t19706)
(.left false 687500000000000000000000000
(.stop 95 t19700 t19707)
(.stop 127 t19701 t19707)))
(.right true 163750000000000000000000000
(.stop 95 t19307 t19208)
(.left false 687500000000000000000000000
(.stop 127 t19700 t19209)
(.stop 127 t19701 t19209))))))
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19302 t19206)
(.right false 300125000000000000000000000
(.stop 95 t19302 t19210)
(.stop 127 t19302 t19211)))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19306 t19206)
(.right false 300125000000000000000000000
(.stop 127 t19306 t19210)
(.stop 159 t19306 t19211)))
(.right true 163750000000000000000000000
(.stop 95 t19307 t19206)
(.right false 300125000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t19700 t19210)
(.stop 159 t19701 t19210))
(.left false 687500000000000000000000000
(.stop 159 t19700 t19211)
(.stop 191 t19701 t19211)))))))))
(.right false 514500000000000000000000000
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19299 t19185)
(.right true 193437500000000000000000000
(.stop 95 t19299 t19708)
(.stop 127 t19299 t19709)))
(.right true 163750000000000000000000000
(.stop 95 t19299 t19187)
(.right true 193437500000000000000000000
(.stop 95 t19299 t19710)
(.stop 127 t19299 t19711))))
(.right false 428750000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19300 t19185)
(.left false 562500000000000000000000000
(.stop 159 t19712 t19186)
(.right true 193437500000000000000000000
(.stop 95 t19713 t19708)
(.stop 127 t19713 t19709))))
(.left false 562500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19312 t19185)
(.left true 372558593750000000000000000
(.stop 127 t19704 t19186)
(.stop 127 t19705 t19186)))
(.right true 163750000000000000000000000
(.stop 95 t19313 t19185)
(.left true 372558593750000000000000000
(.stop 127 t19714 t19186)
(.stop 127 t19715 t19186)))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19300 t19187)
(.left false 562500000000000000000000000
(.stop 159 t19712 t19188)
(.stop 159 t19713 t19188)))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t19704 t19184)
(.stop 191 t19705 t19184))
(.left true 372558593750000000000000000
(.stop 191 t19714 t19184)
(.right true 163750000000000000000000000
(.stop 95 t19715 t19187)
(.stop 127 t19715 t19188)))))))
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19302 t19185)
(.right true 193437500000000000000000000
(.stop 95 t19302 t19708)
(.stop 127 t19302 t19709)))
(.right true 163750000000000000000000000
(.stop 95 t19302 t19187)
(.stop 191 t19302 t19188)))
(.right false 428750000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19306 t19185)
(.right true 193437500000000000000000000
(.stop 95 t19306 t19708)
(.stop 159 t19306 t19709)))
(.right true 163750000000000000000000000
(.stop 127 t19307 t19185)
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t19314 t19708)
(.stop 159 t19314 t19709))
(.left false 687500000000000000000000000
(.stop 159 t19716 t19186)
(.stop 159 t19717 t19186)))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19306 t19187)
(.right true 193437500000000000000000000
(.stop 95 t19306 t19710)
(.stop 159 t19306 t19711)))
(.right true 163750000000000000000000000
(.stop 127 t19307 t19187)
(.left true 372558593750000000000000000
(.left false 687500000000000000000000000
(.stop 127 t19718 t19188)
(.stop 127 t19719 t19188))
(.left false 687500000000000000000000000
(.stop 159 t19716 t19188)
(.stop 159 t19717 t19188))))))))
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19299 t19221)
(.stop 159 t19299 t19222))
(.right true 163750000000000000000000000
(.stop 95 t19299 t19230)
(.stop 159 t19299 t19231)))
(.left true 310859375000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19300 t19221)
(.left false 562500000000000000000000000
(.stop 159 t19712 t19222)
(.stop 159 t19713 t19222)))
(.left false 562500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19712 t19230)
(.stop 159 t19712 t19231))
(.stop 159 t19713 t19195)))
(.right false 600250000000000000000000000
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t19704 t19194)
(.right true 163750000000000000000000000
(.stop 95 t19705 t19221)
(.stop 127 t19705 t19222)))
(.left true 372558593750000000000000000
(.stop 159 t19714 t19194)
(.right true 163750000000000000000000000
(.stop 95 t19715 t19221)
(.stop 159 t19715 t19222))))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t19704 t19195)
(.right true 163750000000000000000000000
(.stop 95 t19705 t19230)
(.stop 159 t19705 t19231)))
(.left true 372558593750000000000000000
(.stop 159 t19714 t19195)
(.right true 163750000000000000000000000
(.stop 95 t19715 t19230)
(.stop 159 t19715 t19231)))))))
(.left true 215937500000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19302 t19221)
(.stop 159 t19302 t19222))
(.stop 159 t19302 t19195))
(.left true 310859375000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19306 t19221)
(.left true 258652343750000000000000000
(.stop 127 t19720 t19222)
(.stop 159 t19721 t19222)))
(.right true 163750000000000000000000000
(.stop 95 t19306 t19230)
(.stop 159 t19306 t19231)))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19314 t19221)
(.stop 191 t19314 t19222))
(.right true 163750000000000000000000000
(.stop 95 t19315 t19221)
(.left false 687500000000000000000000000
(.stop 159 t19716 t19222)
(.stop 159 t19717 t19222))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19314 t19230)
(.stop 159 t19314 t19231))
(.left false 687500000000000000000000000
(.stop 191 t19716 t19195)
(.stop 159 t19717 t19195)))))))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 625000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t19722 t19171)
(.left false 562500000000000000000000000
(.stop 95 t19316 t19172)
(.stop 95 t19317 t19172)))
(.left false 562500000000000000000000000
(.stop 63 t19318 t19638)
(.right false 85750000000000000000000000
(.stop 63 t19319 t19171)
(.stop 63 t19319 t19172))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t19337 t19174)
(.stop 63 t19338 t19174))
(.left true 524433593750000000000000000
(.stop 127 t19333 t19174)
(.stop 95 t19334 t19174)))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t19337 t19176)
(.stop 95 t19338 t19176))
(.left true 524433593750000000000000000
(.stop 191 t19333 t19176)
(.stop 95 t19334 t19176))))
(.right false 257250000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t19318 t19174)
(.stop 95 t19319 t19174))
(.left false 562500000000000000000000000
(.stop 95 t19318 t19176)
(.left true 714277343750000000000000000
(.stop 95 t19320 t19176)
(.stop 63 t19321 t19176))))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t19323 t19171)
(.stop 95 t19324 t19171))
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t19329 t19172)
(.stop 95 t19330 t19172))
(.right true 163750000000000000000000000
(.stop 95 t19324 t19698)
(.left true 524433593750000000000000000
(.stop 95 t19346 t19699)
(.stop 95 t19344 t19699)))))
(.right false 85750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t19723 t19171)
(.left true 714277343750000000000000000
(.stop 95 t19327 t19171)
(.stop 95 t19328 t19171)))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t19325 t19172)
(.stop 63 t19326 t19172))
(.left true 714277343750000000000000000
(.stop 95 t19327 t19172)
(.stop 95 t19328 t19172)))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 687500000000000000000000000
(.right false 214375000000000000000000000
(.stop 191 t19323 t19177)
(.left true 524433593750000000000000000
(.stop 95 t19329 t19178)
(.stop 95 t19330 t19178)))
(.right false 214375000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t19346 t19177)
(.stop 95 t19344 t19177))
(.left true 524433593750000000000000000
(.stop 127 t19346 t19178)
(.stop 95 t19344 t19178))))
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19329 t19206)
(.stop 127 t19329 t19207))
(.right true 163750000000000000000000000
(.stop 95 t19330 t19206)
(.stop 95 t19330 t19207)))
(.right true 163750000000000000000000000
(.stop 159 t19324 t19206)
(.left true 524433593750000000000000000
(.stop 359 t19346 t19207)
(.stop 127 t19344 t19207)))))
(.right false 257250000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t19325 t19174)
(.stop 95 t19326 t19174))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19327 t19671)
(.stop 95 t19327 t19672))
(.right true 163750000000000000000000000
(.stop 95 t19328 t19671)
(.stop 95 t19328 t19672))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.stop 127 t19325 t19176)
(.stop 95 t19326 t19176))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19327 t19206)
(.stop 95 t19327 t19207))
(.right true 163750000000000000000000000
(.stop 127 t19328 t19206)
(.stop 95 t19328 t19207))))))))
(.left false 625000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 562500000000000000000000000
(.stop 47 t19364 t19638)
(.stop 63 t19365 t19638))
(.left false 562500000000000000000000000
(.stop 95 t19364 t19652)
(.right false 257250000000000000000000000
(.stop 63 t19365 t19174)
(.stop 95 t19365 t19176))))
(.right false 171500000000000000000000000
(.stop 47 t19724 t19638)
(.stop 63 t19724 t19652)))
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t19375 t19638)
(.stop 47 t19376 t19638))
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.stop 63 t19373 t19171)
(.stop 95 t19373 t19172))
(.stop 63 t19374 t19638)))
(.right false 257250000000000000000000000
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t19375 t19174)
(.stop 47 t19376 t19174))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19373 t19671)
(.stop 63 t19373 t19672))
(.stop 63 t19374 t19174)))
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t19375 t19176)
(.stop 63 t19376 t19176))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19373 t19206)
(.stop 95 t19373 t19207))
(.stop 95 t19374 t19176)))))
(.right false 171500000000000000000000000
(.left false 687500000000000000000000000
(.stop 47 t19377 t19638)
(.stop 63 t19378 t19638))
(.left false 687500000000000000000000000
(.stop 63 t19377 t19652)
(.left true 1207871093750000000000000000
(.stop 63 t19383 t19652)
(.stop 47 t19384 t19652)))))))
(.left true 823437500000000000000000000
(.left false 625000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t19337 t19183)
(.stop 95 t19338 t19183))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19333 t19185)
(.stop 127 t19333 t19186))
(.stop 127 t19334 t19183)))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.stop 159 t19337 t19184)
(.stop 127 t19338 t19184))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19333 t19187)
(.stop 127 t19333 t19188))
(.stop 159 t19334 t19184))))
(.left false 562500000000000000000000000
(.right false 428750000000000000000000000
(.stop 127 t19318 t19183)
(.left true 714277343750000000000000000
(.stop 95 t19335 t19184)
(.stop 63 t19336 t19184)))
(.right false 428750000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t19320 t19183)
(.stop 95 t19321 t19183))
(.left true 714277343750000000000000000
(.stop 95 t19320 t19184)
(.stop 95 t19321 t19184)))))
(.left true 614609375000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19337 t19221)
(.stop 127 t19337 t19222))
(.right true 163750000000000000000000000
(.stop 95 t19337 t19230)
(.stop 159 t19337 t19231)))
(.right false 600250000000000000000000000
(.stop 127 t19338 t19194)
(.stop 191 t19338 t19195)))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19333 t19221)
(.stop 159 t19333 t19222))
(.right true 163750000000000000000000000
(.stop 95 t19333 t19230)
(.stop 255 t19333 t19231)))
(.right false 600250000000000000000000000
(.stop 255 t19334 t19194)
(.right true 163750000000000000000000000
(.stop 95 t19334 t19230)
(.stop 159 t19334 t19231)))))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.stop 95 t19335 t19194)
(.stop 127 t19335 t19195))
(.right false 600250000000000000000000000
(.stop 95 t19336 t19194)
(.stop 95 t19336 t19195)))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.stop 127 t19320 t19194)
(.stop 159 t19320 t19195))
(.right false 600250000000000000000000000
(.stop 95 t19321 t19194)
(.stop 127 t19321 t19195))))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19329 t19185)
(.stop 127 t19329 t19186))
(.right true 163750000000000000000000000
(.stop 95 t19346 t19185)
(.stop 159 t19346 t19186)))
(.left false 687500000000000000000000000
(.stop 159 t19330 t19183)
(.right true 163750000000000000000000000
(.stop 95 t19344 t19185)
(.stop 127 t19344 t19186))))
(.left true 524433593750000000000000000
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19329 t19187)
(.stop 159 t19329 t19188))
(.right true 163750000000000000000000000
(.stop 95 t19346 t19187)
(.stop 159 t19346 t19188)))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19330 t19187)
(.stop 127 t19330 t19188))
(.right true 163750000000000000000000000
(.stop 127 t19344 t19187)
(.stop 159 t19344 t19188)))))
(.right false 428750000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.stop 159 t19325 t19183)
(.stop 127 t19326 t19183))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19327 t19185)
(.stop 127 t19327 t19186))
(.right true 163750000000000000000000000
(.stop 159 t19328 t19185)
(.stop 95 t19328 t19186))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19325 t19187)
(.stop 127 t19325 t19188))
(.stop 159 t19326 t19184))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t19327 t19187)
(.stop 159 t19327 t19188))
(.right true 163750000000000000000000000
(.stop 191 t19328 t19187)
(.stop 127 t19328 t19188))))))
(.left true 614609375000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19329 t19221)
(.stop 191 t19329 t19222))
(.right true 163750000000000000000000000
(.stop 95 t19346 t19221)
(.stop 159 t19346 t19222)))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19329 t19230)
(.stop 191 t19329 t19231))
(.right true 163750000000000000000000000
(.stop 95 t19346 t19230)
(.stop 159 t19346 t19231))))
(.left false 687500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19330 t19221)
(.stop 159 t19330 t19222))
(.right true 163750000000000000000000000
(.stop 127 t19330 t19230)
(.stop 191 t19330 t19231)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19344 t19221)
(.stop 191 t19344 t19222))
(.right true 163750000000000000000000000
(.stop 127 t19344 t19230)
(.stop 255 t19344 t19231)))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19325 t19221)
(.stop 127 t19325 t19222))
(.right true 163750000000000000000000000
(.stop 159 t19325 t19230)
(.stop 159 t19325 t19231)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19326 t19221)
(.stop 95 t19326 t19222))
(.left true 767670898437500000000000000
(.stop 159 t19354 t19195)
(.stop 159 t19355 t19195))))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t19327 t19221)
(.stop 191 t19327 t19222))
(.right true 163750000000000000000000000
(.stop 191 t19327 t19230)
(.stop 191 t19327 t19231)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t19348 t19221)
(.stop 159 t19349 t19221))
(.stop 159 t19328 t19222))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t19348 t19230)
(.stop 159 t19349 t19230))
(.stop 159 t19328 t19231))))))))
(.left false 625000000000000000000000000
(.right false 514500000000000000000000000
(.left true 1070234375000000000000000000
(.left false 562500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t19370 t19655)
(.stop 47 t19371 t19655))
(.left true 942089843750000000000000000
(.right false 428750000000000000000000000
(.stop 63 t19366 t19183)
(.stop 63 t19366 t19184))
(.stop 63 t19367 t19655)))
(.left false 562500000000000000000000000
(.stop 47 t19368 t19655)
(.stop 47 t19369 t19655)))
(.left true 1070234375000000000000000000
(.left false 562500000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t19370 t19189)
(.stop 63 t19371 t19189))
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.stop 95 t19366 t19194)
(.stop 95 t19366 t19195))
(.stop 95 t19367 t19189)))
(.left false 562500000000000000000000000
(.stop 47 t19368 t19189)
(.stop 63 t19369 t19189))))
(.right false 514500000000000000000000000
(.left true 1070234375000000000000000000
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.right false 428750000000000000000000000
(.stop 95 t19375 t19183)
(.stop 127 t19375 t19184))
(.right false 428750000000000000000000000
(.stop 63 t19376 t19183)
(.stop 63 t19376 t19184)))
(.left true 942089843750000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19373 t19185)
(.stop 95 t19373 t19186))
(.right true 163750000000000000000000000
(.stop 159 t19373 t19187)
(.stop 95 t19373 t19188)))
(.right false 428750000000000000000000000
(.stop 95 t19374 t19183)
(.stop 127 t19374 t19184))))
(.left false 687500000000000000000000000
(.stop 63 t19377 t19655)
(.left true 1207871093750000000000000000
(.stop 63 t19383 t19655)
(.stop 47 t19384 t19655))))
(.left true 1070234375000000000000000000
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.stop 255 t19375 t19194)
(.left true 881577148437500000000000000
(.stop 127 t19725 t19195)
(.stop 95 t19726 t19195)))
(.right false 600250000000000000000000000
(.stop 95 t19376 t19194)
(.stop 95 t19376 t19195)))
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.left true 881577148437500000000000000
(.right true 163750000000000000000000000
(.stop 127 t19379 t19221)
(.stop 95 t19379 t19222))
(.stop 159 t19380 t19194))
(.left true 881577148437500000000000000
(.right true 163750000000000000000000000
(.stop 159 t19379 t19230)
(.stop 127 t19379 t19231))
(.left false 718750000000000000000000000
(.stop 127 t19727 t19195)
(.stop 127 t19728 t19195))))
(.right false 600250000000000000000000000
(.stop 127 t19374 t19194)
(.stop 255 t19374 t19195))))
(.left false 687500000000000000000000000
(.stop 95 t19377 t19189)
(.left true 1207871093750000000000000000
(.stop 95 t19383 t19189)
(.stop 47 t19384 t19189)))))))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 875000000000000000000000000
(.right false 85750000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t19385 t19171)
(.left true 310859375000000000000000000
(.stop 127 t19389 t19171)
(.right true 163750000000000000000000000
(.stop 95 t19390 t19729)
(.left false 812500000000000000000000000
(.stop 95 t19730 t19731)
(.stop 95 t19732 t19731)))))
(.left true 215937500000000000000000000
(.right false 128625000000000000000000000
(.stop 95 t19385 t19200)
(.stop 95 t19385 t19201))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t19389 t19698)
(.stop 159 t19389 t19699))
(.right true 163750000000000000000000000
(.stop 95 t19390 t19698)
(.right false 128625000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t19730 t19702)
(.stop 95 t19732 t19702))
(.left false 812500000000000000000000000
(.stop 95 t19730 t19703)
(.stop 127 t19732 t19703)))))))
(.right false 85750000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t19387 t19171)
(.left true 310859375000000000000000000
(.stop 127 t19391 t19171)
(.right true 163750000000000000000000000
(.stop 95 t19392 t19729)
(.left false 937500000000000000000000000
(.stop 127 t19733 t19731)
(.right false 42875000000000000000000000
(.stop 95 t19734 t19735)
(.stop 95 t19734 t19736))))))
(.left true 215937500000000000000000000
(.right false 128625000000000000000000000
(.stop 95 t19387 t19200)
(.stop 95 t19387 t19201))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t19391 t19698)
(.right false 128625000000000000000000000
(.stop 95 t19391 t19702)
(.stop 95 t19391 t19703)))
(.right true 163750000000000000000000000
(.stop 95 t19392 t19698)
(.right false 128625000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t19733 t19702)
(.stop 95 t19734 t19702))
(.left false 937500000000000000000000000
(.stop 127 t19733 t19703)
(.stop 127 t19734 t19703))))))))
(.right false 257250000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t19385 t19177)
(.stop 127 t19385 t19178))
(.right false 214375000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t19389 t19706)
(.stop 95 t19389 t19707))
(.right true 163750000000000000000000000
(.stop 95 t19390 t19706)
(.left false 812500000000000000000000000
(.stop 127 t19730 t19707)
(.stop 127 t19732 t19707))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19389 t19208)
(.stop 127 t19389 t19209))
(.right true 163750000000000000000000000
(.stop 95 t19390 t19208)
(.left false 812500000000000000000000000
(.stop 159 t19730 t19209)
(.stop 191 t19732 t19209))))))
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.stop 127 t19387 t19177)
(.stop 127 t19387 t19178))
(.right false 214375000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t19391 t19706)
(.stop 95 t19391 t19707))
(.right true 163750000000000000000000000
(.stop 95 t19392 t19706)
(.left false 937500000000000000000000000
(.stop 159 t19733 t19707)
(.stop 159 t19734 t19707))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19391 t19208)
(.stop 127 t19391 t19209))
(.right true 163750000000000000000000000
(.stop 95 t19392 t19208)
(.left false 937500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t19733 t19737)
(.stop 127 t19733 t19738))
(.right true 193437500000000000000000000
(.stop 95 t19734 t19737)
(.stop 127 t19734 t19738))))))))
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19385 t19206)
(.right false 300125000000000000000000000
(.stop 95 t19385 t19210)
(.stop 127 t19385 t19211)))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19389 t19206)
(.right false 300125000000000000000000000
(.stop 127 t19389 t19210)
(.stop 159 t19389 t19211)))
(.right true 163750000000000000000000000
(.stop 127 t19390 t19206)
(.right false 300125000000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t19730 t19210)
(.right true 193437500000000000000000000
(.stop 95 t19732 t19739)
(.stop 127 t19732 t19740)))
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t19741 t19211)
(.stop 127 t19742 t19211))
(.right true 193437500000000000000000000
(.stop 95 t19732 t19743)
(.stop 127 t19732 t19744)))))))
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19387 t19206)
(.right false 300125000000000000000000000
(.stop 95 t19387 t19210)
(.stop 127 t19387 t19211)))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19391 t19206)
(.right false 300125000000000000000000000
(.stop 127 t19391 t19210)
(.stop 159 t19391 t19211)))
(.right true 163750000000000000000000000
(.stop 95 t19392 t19206)
(.right false 300125000000000000000000000
(.left false 937500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t19733 t19739)
(.stop 127 t19733 t19740))
(.right true 193437500000000000000000000
(.stop 95 t19734 t19739)
(.stop 127 t19734 t19740)))
(.left false 937500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t19733 t19743)
(.stop 127 t19733 t19744))
(.stop 191 t19734 t19211)))))))))
(.right false 514500000000000000000000000
(.right false 428750000000000000000000000
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19393 t19185)
(.left false 875000000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t19385 t19708)
(.stop 127 t19385 t19709))
(.right true 193437500000000000000000000
(.stop 95 t19387 t19708)
(.stop 127 t19387 t19709))))
(.left false 875000000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19389 t19185)
(.right true 193437500000000000000000000
(.stop 95 t19389 t19708)
(.stop 159 t19389 t19709)))
(.right true 163750000000000000000000000
(.stop 127 t19390 t19185)
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t19745 t19708)
(.stop 159 t19745 t19709))
(.right true 193437500000000000000000000
(.stop 127 t19746 t19708)
(.left false 812500000000000000000000000
(.stop 127 t19742 t19709)
(.stop 127 t19747 t19709))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19391 t19185)
(.right true 193437500000000000000000000
(.stop 95 t19391 t19708)
(.stop 159 t19391 t19709)))
(.right true 163750000000000000000000000
(.stop 127 t19392 t19185)
(.right true 193437500000000000000000000
(.stop 127 t19392 t19708)
(.left false 937500000000000000000000000
(.stop 191 t19733 t19709)
(.stop 159 t19734 t19709)))))))
(.left true 215937500000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19385 t19187)
(.stop 159 t19385 t19188))
(.right true 163750000000000000000000000
(.stop 95 t19387 t19187)
(.stop 159 t19387 t19188)))
(.left false 875000000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19389 t19187)
(.right true 193437500000000000000000000
(.stop 95 t19389 t19710)
(.stop 159 t19389 t19711)))
(.right true 163750000000000000000000000
(.stop 127 t19390 t19187)
(.left true 372558593750000000000000000
(.stop 191 t19745 t19188)
(.left false 812500000000000000000000000
(.stop 159 t19742 t19188)
(.stop 159 t19747 t19188)))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19391 t19187)
(.right true 193437500000000000000000000
(.stop 95 t19391 t19710)
(.stop 127 t19391 t19711)))
(.right true 163750000000000000000000000
(.stop 127 t19392 t19187)
(.right true 193437500000000000000000000
(.stop 127 t19392 t19710)
(.left true 372558593750000000000000000
(.stop 127 t19748 t19711)
(.stop 159 t19749 t19711))))))))
(.left true 215937500000000000000000000
(.right false 600250000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19385 t19221)
(.stop 127 t19385 t19222))
(.right true 163750000000000000000000000
(.stop 95 t19387 t19221)
(.stop 127 t19387 t19222)))
(.left false 875000000000000000000000000
(.stop 159 t19385 t19195)
(.stop 127 t19387 t19195)))
(.left false 875000000000000000000000000
(.left true 310859375000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19389 t19221)
(.stop 159 t19389 t19222))
(.stop 191 t19389 t19195))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19390 t19221)
(.left true 372558593750000000000000000
(.stop 159 t19745 t19222)
(.left false 812500000000000000000000000
(.stop 127 t19742 t19222)
(.stop 127 t19747 t19222))))
(.left true 372558593750000000000000000
(.stop 159 t19745 t19195)
(.right true 163750000000000000000000000
(.stop 95 t19746 t19230)
(.stop 191 t19746 t19231)))))
(.left true 310859375000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19391 t19221)
(.stop 159 t19391 t19222))
(.stop 159 t19391 t19195))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19392 t19221)
(.left true 372558593750000000000000000
(.stop 127 t19748 t19222)
(.stop 159 t19749 t19222)))
(.right true 163750000000000000000000000
(.stop 127 t19392 t19230)
(.left true 372558593750000000000000000
(.stop 127 t19748 t19231)
(.stop 159 t19749 t19231)))))))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.right false 171500000000000000000000000
(.left false 875000000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t19551 t19171)
(.stop 95 t19409 t19171))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t19411 t19729)
(.stop 95 t19411 t19731))
(.stop 127 t19410 t19171)))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19396 t19698)
(.left true 524433593750000000000000000
(.stop 127 t19551 t19699)
(.stop 95 t19409 t19699)))
(.right true 163750000000000000000000000
(.stop 127 t19397 t19698)
(.left true 524433593750000000000000000
(.right false 128625000000000000000000000
(.stop 95 t19411 t19702)
(.stop 95 t19411 t19703))
(.stop 159 t19410 t19699)))))
(.right false 85750000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t19398 t19171)
(.right true 163750000000000000000000000
(.stop 95 t19399 t19729)
(.stop 63 t19399 t19731)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19400 t19729)
(.stop 95 t19400 t19731))
(.right true 163750000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t19401 t19729)
(.stop 95 t19402 t19729))
(.stop 95 t19405 t19731))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19398 t19698)
(.stop 95 t19398 t19699))
(.right true 163750000000000000000000000
(.stop 95 t19399 t19698)
(.stop 95 t19399 t19699)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19400 t19698)
(.stop 127 t19400 t19699))
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.stop 127 t19405 t19750)
(.stop 127 t19405 t19751))
(.stop 127 t19405 t19699))))))
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19428 t19729)
(.stop 95 t19428 t19731))
(.right true 163750000000000000000000000
(.stop 95 t19429 t19729)
(.stop 95 t19429 t19731)))
(.right true 163750000000000000000000000
(.stop 95 t19427 t19729)
(.left true 524433593750000000000000000
(.stop 127 t19430 t19731)
(.stop 127 t19431 t19731))))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t19428 t19698)
(.stop 95 t19429 t19698))
(.right false 128625000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t19428 t19702)
(.stop 95 t19429 t19702))
(.left true 524433593750000000000000000
(.stop 95 t19428 t19703)
(.stop 95 t19429 t19703))))
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t19430 t19698)
(.stop 95 t19431 t19698))
(.right false 128625000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t19430 t19702)
(.stop 95 t19431 t19702))
(.left true 524433593750000000000000000
(.stop 127 t19430 t19703)
(.stop 127 t19431 t19703))))))
(.right false 85750000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19432 t19729)
(.stop 127 t19432 t19731))
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.left true 767670898437500000000000000
(.stop 95 t19437 t19729)
(.stop 95 t19438 t19729))
(.left true 767670898437500000000000000
(.stop 95 t19434 t19729)
(.stop 95 t19435 t19729)))
(.left false 906250000000000000000000000
(.stop 95 t19433 t19731)
(.stop 95 t19436 t19731))))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 42875000000000000000000000
(.stop 95 t19452 t19752)
(.stop 95 t19452 t19753))
(.right false 42875000000000000000000000
(.stop 95 t19452 t19735)
(.stop 95 t19452 t19736)))
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 95 t19443 t19729)
(.right false 42875000000000000000000000
(.stop 95 t19444 t19752)
(.stop 127 t19444 t19753)))
(.left true 767670898437500000000000000
(.stop 127 t19447 t19729)
(.right false 42875000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t19448 t19752)
(.stop 127 t19449 t19752))
(.left false 984375000000000000000000000
(.stop 127 t19448 t19753)
(.stop 127 t19449 t19753)))))
(.left false 968750000000000000000000000
(.right false 42875000000000000000000000
(.stop 95 t19754 t19735)
(.stop 95 t19754 t19736))
(.right false 42875000000000000000000000
(.stop 95 t19755 t19735)
(.stop 95 t19755 t19736))))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.stop 95 t19432 t19750)
(.stop 95 t19432 t19751))
(.right false 128625000000000000000000000
(.stop 95 t19432 t19702)
(.stop 95 t19432 t19703)))
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t19433 t19750)
(.left true 767670898437500000000000000
(.stop 95 t19434 t19750)
(.stop 95 t19435 t19750)))
(.left false 906250000000000000000000000
(.stop 127 t19433 t19751)
(.left true 767670898437500000000000000
(.stop 95 t19434 t19751)
(.stop 95 t19435 t19751))))
(.right false 128625000000000000000000000
(.stop 95 t19756 t19702)
(.stop 127 t19756 t19703))))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.stop 95 t19452 t19750)
(.stop 95 t19452 t19751))
(.right false 128625000000000000000000000
(.stop 127 t19452 t19702)
(.stop 127 t19452 t19703)))
(.right true 163750000000000000000000000
(.right false 128625000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 95 t19443 t19750)
(.stop 127 t19444 t19750))
(.left true 767670898437500000000000000
(.stop 95 t19447 t19750)
(.stop 159 t19453 t19750)))
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 95 t19443 t19751)
(.stop 127 t19444 t19751))
(.left true 767670898437500000000000000
(.stop 95 t19447 t19751)
(.stop 127 t19453 t19751))))
(.right false 128625000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t19754 t19702)
(.stop 127 t19755 t19702))
(.left false 968750000000000000000000000
(.stop 95 t19754 t19703)
(.stop 127 t19755 t19703)))))))))
(.left false 875000000000000000000000000
(.right false 257250000000000000000000000
(.left true 614609375000000000000000000
(.right false 214375000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 159 t19551 t19177)
(.stop 127 t19409 t19177))
(.right true 163750000000000000000000000
(.stop 95 t19397 t19706)
(.left true 524433593750000000000000000
(.stop 95 t19411 t19707)
(.stop 95 t19410 t19707))))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19551 t19208)
(.stop 95 t19551 t19209))
(.stop 127 t19409 t19178))
(.right true 163750000000000000000000000
(.stop 127 t19397 t19208)
(.left true 524433593750000000000000000
(.stop 127 t19411 t19209)
(.stop 95 t19410 t19209)))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right false 214375000000000000000000000
(.stop 127 t19398 t19177)
(.stop 159 t19398 t19178))
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.stop 95 t19399 t19706)
(.stop 127 t19399 t19208))
(.stop 95 t19399 t19672)))
(.left true 714277343750000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19400 t19706)
(.stop 95 t19400 t19707))
(.right true 163750000000000000000000000
(.stop 95 t19400 t19208)
(.stop 95 t19400 t19209)))
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.stop 191 t19405 t19706)
(.left true 767670898437500000000000000
(.stop 95 t19413 t19208)
(.stop 127 t19415 t19208)))
(.right false 214375000000000000000000000
(.stop 95 t19405 t19707)
(.stop 95 t19405 t19209))))))
(.left true 614609375000000000000000000
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t19408 t19206)
(.left false 812500000000000000000000000
(.stop 95 t19409 t19206)
(.stop 95 t19410 t19206)))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.stop 127 t19551 t19210)
(.stop 127 t19551 t19211))
(.right false 300125000000000000000000000
(.stop 95 t19409 t19210)
(.stop 127 t19409 t19211)))
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.stop 127 t19411 t19210)
(.stop 127 t19411 t19211))
(.right false 300125000000000000000000000
(.stop 127 t19410 t19210)
(.stop 127 t19410 t19211)))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19398 t19206)
(.stop 127 t19398 t19207))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t19418 t19206)
(.stop 127 t19419 t19206))
(.stop 127 t19399 t19207)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t19400 t19206)
(.right false 300125000000000000000000000
(.stop 95 t19400 t19210)
(.stop 127 t19400 t19211)))
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t19413 t19757)
(.stop 127 t19415 t19757))
(.left true 767670898437500000000000000
(.stop 127 t19413 t19758)
(.stop 159 t19415 t19758)))
(.right false 300125000000000000000000000
(.stop 127 t19405 t19210)
(.stop 127 t19405 t19211)))))))
(.right false 257250000000000000000000000
(.left true 614609375000000000000000000
(.right false 214375000000000000000000000
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19426 t19706)
(.left true 524433593750000000000000000
(.stop 127 t19428 t19707)
(.stop 95 t19429 t19707)))
(.right true 163750000000000000000000000
(.stop 127 t19427 t19706)
(.left true 524433593750000000000000000
(.stop 127 t19430 t19707)
(.stop 127 t19431 t19707))))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19426 t19208)
(.left true 524433593750000000000000000
(.stop 127 t19428 t19209)
(.stop 127 t19429 t19209)))
(.right true 163750000000000000000000000
(.stop 127 t19427 t19208)
(.left true 524433593750000000000000000
(.stop 127 t19430 t19209)
(.stop 127 t19431 t19209)))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19432 t19706)
(.stop 95 t19432 t19707))
(.right true 163750000000000000000000000
(.stop 127 t19432 t19208)
(.stop 127 t19432 t19209)))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t19433 t19706)
(.stop 191 t19436 t19706))
(.stop 127 t19756 t19707))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t19458 t19208)
(.stop 191 t19759 t19208))
(.stop 127 t19756 t19209))))
(.left true 714277343750000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19452 t19706)
(.stop 127 t19452 t19707))
(.right true 163750000000000000000000000
(.stop 127 t19452 t19208)
(.stop 127 t19452 t19209)))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 95 t19443 t19706)
(.stop 127 t19444 t19706))
(.left true 767670898437500000000000000
(.stop 95 t19447 t19706)
(.stop 127 t19453 t19706)))
(.left false 968750000000000000000000000
(.stop 127 t19754 t19707)
(.stop 127 t19755 t19707)))
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.left true 767670898437500000000000000
(.stop 95 t19443 t19208)
(.stop 127 t19444 t19208))
(.left true 767670898437500000000000000
(.stop 127 t19447 t19208)
(.stop 127 t19453 t19208)))
(.right true 193437500000000000000000000
(.stop 127 t19760 t19737)
(.stop 95 t19760 t19738)))))))
(.left true 614609375000000000000000000
(.right true 163750000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t19428 t19206)
(.stop 127 t19429 t19206))
(.left true 524433593750000000000000000
(.stop 95 t19430 t19206)
(.stop 127 t19431 t19206)))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.stop 127 t19428 t19210)
(.stop 127 t19428 t19211))
(.right false 300125000000000000000000000
(.stop 127 t19429 t19210)
(.stop 127 t19429 t19211)))
(.right false 300125000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t19430 t19210)
(.stop 127 t19431 t19210))
(.left true 524433593750000000000000000
(.stop 127 t19430 t19211)
(.stop 127 t19431 t19211)))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.stop 127 t19432 t19757)
(.stop 127 t19432 t19758))
(.right false 300125000000000000000000000
(.stop 127 t19432 t19210)
(.stop 127 t19432 t19211)))
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t19458 t19757)
(.stop 191 t19759 t19757))
(.left true 767670898437500000000000000
(.stop 127 t19458 t19758)
(.stop 255 t19759 t19758)))
(.right false 300125000000000000000000000
(.stop 159 t19756 t19210)
(.stop 159 t19756 t19211))))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.stop 127 t19452 t19757)
(.stop 127 t19452 t19758))
(.right false 300125000000000000000000000
(.stop 127 t19452 t19210)
(.stop 127 t19452 t19211)))
(.right true 163750000000000000000000000
(.right false 300125000000000000000000000
(.left false 968750000000000000000000000
(.stop 319 t19754 t19757)
(.left true 767670898437500000000000000
(.stop 127 t19447 t19757)
(.stop 127 t19453 t19757)))
(.left true 767670898437500000000000000
(.stop 159 t19463 t19758)
(.stop 319 t19761 t19758)))
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t19760 t19739)
(.stop 95 t19760 t19740))
(.right true 193437500000000000000000000
(.stop 127 t19760 t19743)
(.stop 95 t19760 t19744))))))))))
(.left false 875000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.stop 127 t19468 t19171)
(.right true 163750000000000000000000000
(.stop 95 t19468 t19698)
(.stop 63 t19468 t19699)))
(.right false 85750000000000000000000000
(.stop 63 t19469 t19171)
(.stop 95 t19469 t19172)))
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t19470 t19729)
(.stop 95 t19471 t19729))
(.stop 95 t19762 t19731))
(.right true 163750000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t19470 t19698)
(.stop 127 t19471 t19698))
(.stop 95 t19762 t19699)))
(.right false 85750000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t19475 t19171)
(.stop 95 t19476 t19171))
(.right true 163750000000000000000000000
(.stop 255 t19474 t19698)
(.stop 63 t19474 t19699)))))
(.right false 257250000000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 95 t19477 t19671)
(.stop 95 t19478 t19671))
(.stop 95 t19468 t19672))
(.right true 163750000000000000000000000
(.stop 95 t19469 t19671)
(.stop 63 t19469 t19672)))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t19470 t19706)
(.stop 95 t19471 t19706))
(.left true 881577148437500000000000000
(.stop 127 t19581 t19208)
(.stop 127 t19582 t19208)))
(.right false 214375000000000000000000000
(.stop 95 t19762 t19707)
(.stop 95 t19762 t19209)))
(.right true 163750000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t19475 t19671)
(.stop 95 t19476 t19671))
(.stop 63 t19474 t19672))))
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t19477 t19206)
(.stop 95 t19478 t19206))
(.stop 95 t19468 t19207))
(.right true 163750000000000000000000000
(.stop 95 t19469 t19206)
(.stop 63 t19469 t19207)))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.left false 843750000000000000000000000
(.stop 127 t19479 t19206)
(.stop 127 t19472 t19206))
(.left false 843750000000000000000000000
(.stop 95 t19480 t19206)
(.stop 127 t19473 t19206)))
(.right false 300125000000000000000000000
(.stop 95 t19762 t19210)
(.stop 95 t19762 t19211)))
(.right true 163750000000000000000000000
(.left true 1004975585937500000000000000
(.stop 127 t19481 t19206)
(.stop 95 t19482 t19206))
(.stop 95 t19474 t19207))))))
(.right false 171500000000000000000000000
(.left false 812500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 63 t19486 t19638)
(.stop 47 t19487 t19638))
(.left true 1207871093750000000000000000
(.right false 85750000000000000000000000
(.stop 63 t19484 t19171)
(.stop 63 t19484 t19172))
(.stop 47 t19485 t19638)))
(.left false 812500000000000000000000000
(.left true 1207871093750000000000000000
(.right false 257250000000000000000000000
(.stop 63 t19486 t19174)
(.stop 63 t19486 t19176))
(.stop 47 t19487 t19652))
(.left true 1207871093750000000000000000
(.right false 257250000000000000000000000
(.stop 95 t19484 t19174)
(.stop 95 t19484 t19176))
(.stop 47 t19485 t19652)))))
(.right false 171500000000000000000000000
(.left true 1070234375000000000000000000
(.left false 937500000000000000000000000
(.right false 85750000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.stop 95 t19491 t19729)
(.stop 95 t19494 t19729))
(.left true 881577148437500000000000000
(.stop 127 t19489 t19729)
(.stop 95 t19490 t19729)))
(.left false 906250000000000000000000000
(.stop 95 t19488 t19731)
(.stop 95 t19763 t19731)))
(.left false 906250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19495 t19729)
(.stop 63 t19495 t19731))
(.right true 163750000000000000000000000
(.left true 1004975585937500000000000000
(.stop 95 t19496 t19729)
(.stop 95 t19497 t19729))
(.stop 63 t19764 t19731))))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t19491 t19698)
(.stop 95 t19494 t19698))
(.right false 128625000000000000000000000
(.left true 881577148437500000000000000
(.stop 95 t19489 t19750)
(.stop 95 t19490 t19750))
(.left true 881577148437500000000000000
(.stop 95 t19489 t19751)
(.stop 95 t19490 t19751))))
(.right false 128625000000000000000000000
(.stop 95 t19765 t19702)
(.stop 127 t19765 t19703)))
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t19495 t19698)
(.left true 1004975585937500000000000000
(.stop 95 t19496 t19698)
(.stop 95 t19497 t19698)))
(.stop 95 t19766 t19699))))
(.right false 85750000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.right false 42875000000000000000000000
(.stop 127 t19500 t19752)
(.stop 127 t19500 t19753))
(.right false 42875000000000000000000000
(.stop 127 t19501 t19752)
(.stop 127 t19501 t19753)))
(.left true 881577148437500000000000000
(.right false 42875000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t19502 t19752)
(.left true 852210693359375000000000000
(.stop 127 t19503 t19752)
(.right false 21437500000000000000000000
(.stop 127 t19504 t19767)
(.stop 127 t19504 t19768))))
(.left false 984375000000000000000000000
(.stop 127 t19502 t19753)
(.left true 852210693359375000000000000
(.stop 127 t19503 t19753)
(.stop 159 t19504 t19753))))
(.right false 42875000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t19509 t19752)
(.left true 911536865234375000000000000
(.right false 21437500000000000000000000
(.stop 127 t19510 t19767)
(.stop 127 t19510 t19768))
(.stop 127 t19511 t19752)))
(.left false 984375000000000000000000000
(.stop 127 t19509 t19753)
(.left true 911536865234375000000000000
(.stop 159 t19510 t19753)
(.stop 127 t19511 t19753))))))
(.left false 968750000000000000000000000
(.stop 127 t19769 t19731)
(.left true 881577148437500000000000000
(.stop 95 t19521 t19731)
(.stop 95 t19539 t19731))))
(.left false 968750000000000000000000000
(.right true 163750000000000000000000000
(.left true 1004975585937500000000000000
(.stop 127 t19515 t19729)
(.stop 95 t19516 t19729))
(.stop 95 t19770 t19731))
(.right true 163750000000000000000000000
(.left true 1004975585937500000000000000
(.right false 42875000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t19517 t19752)
(.stop 127 t19518 t19752))
(.left false 984375000000000000000000000
(.stop 95 t19517 t19753)
(.stop 127 t19518 t19753)))
(.stop 95 t19519 t19729))
(.stop 95 t19771 t19731))))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.right false 128625000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t19500 t19750)
(.stop 127 t19501 t19750))
(.left true 881577148437500000000000000
(.stop 127 t19500 t19751)
(.stop 127 t19501 t19751)))
(.right false 128625000000000000000000000
(.left true 881577148437500000000000000
(.left false 984375000000000000000000000
(.stop 127 t19502 t19750)
(.left true 852210693359375000000000000
(.stop 127 t19503 t19750)
(.stop 127 t19504 t19750)))
(.left false 984375000000000000000000000
(.stop 127 t19509 t19750)
(.left true 911536865234375000000000000
(.stop 127 t19510 t19750)
(.stop 127 t19511 t19750))))
(.left true 881577148437500000000000000
(.left false 984375000000000000000000000
(.stop 127 t19502 t19751)
(.stop 159 t19520 t19751))
(.left false 984375000000000000000000000
(.stop 127 t19509 t19751)
(.stop 159 t19514 t19751)))))
(.right false 128625000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t19769 t19702)
(.stop 95 t19772 t19702))
(.left false 968750000000000000000000000
(.stop 95 t19769 t19703)
(.stop 127 t19772 t19703))))
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.left true 1004975585937500000000000000
(.right false 128625000000000000000000000
(.stop 95 t19515 t19750)
(.stop 95 t19515 t19751))
(.stop 95 t19516 t19698))
(.left true 1004975585937500000000000000
(.right false 128625000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t19517 t19750)
(.stop 127 t19518 t19750))
(.stop 191 t19532 t19751))
(.stop 159 t19519 t19698)))
(.left false 968750000000000000000000000
(.stop 95 t19770 t19699)
(.stop 95 t19771 t19699))))))
(.left false 937500000000000000000000000
(.left true 1207871093750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t19542 t19171)
(.left false 906250000000000000000000000
(.stop 63 t19547 t19172)
(.stop 95 t19548 t19172)))
(.stop 63 t19543 t19638))
(.left true 1207871093750000000000000000
(.right false 85750000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t19544 t19171)
(.left true 1137866210937500000000000000
(.stop 95 t19549 t19171)
(.stop 63 t19550 t19171)))
(.left false 968750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19544 t19698)
(.stop 63 t19544 t19699))
(.right true 163750000000000000000000000
(.stop 95 t19545 t19698)
(.stop 63 t19545 t19699))))
(.stop 127 t19546 t19638))))
(.left true 1070234375000000000000000000
(.right false 257250000000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.right false 214375000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t19488 t19706)
(.stop 319 t19763 t19706))
(.left false 906250000000000000000000000
(.stop 127 t19488 t19208)
(.stop 191 t19763 t19208)))
(.right false 214375000000000000000000000
(.stop 127 t19765 t19707)
(.stop 127 t19765 t19209)))
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.left true 1004975585937500000000000000
(.stop 95 t19498 t19671)
(.stop 95 t19499 t19671))
(.left true 1004975585937500000000000000
(.stop 159 t19496 t19671)
(.stop 95 t19497 t19671)))
(.stop 127 t19766 t19672)))
(.left true 942089843750000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.stop 127 t19500 t19706)
(.stop 127 t19501 t19706))
(.left true 881577148437500000000000000
(.stop 255 t19521 t19706)
(.stop 255 t19539 t19706)))
(.left false 968750000000000000000000000
(.stop 95 t19769 t19707)
(.stop 127 t19772 t19707)))
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.stop 159 t19500 t19208)
(.stop 127 t19501 t19208))
(.left true 881577148437500000000000000
(.stop 191 t19521 t19208)
(.stop 159 t19539 t19208)))
(.left false 968750000000000000000000000
(.stop 95 t19769 t19209)
(.stop 127 t19772 t19209))))
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.left true 1004975585937500000000000000
(.right false 214375000000000000000000000
(.stop 127 t19515 t19706)
(.stop 127 t19515 t19208))
(.stop 127 t19516 t19671))
(.right false 214375000000000000000000000
(.left true 1004975585937500000000000000
(.stop 159 t19532 t19706)
(.stop 95 t19519 t19706))
(.left true 1004975585937500000000000000
(.stop 159 t19532 t19208)
(.stop 95 t19519 t19208))))
(.right false 214375000000000000000000000
(.stop 127 t19773 t19707)
(.stop 127 t19773 t19209)))))
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.left false 906250000000000000000000000
(.stop 191 t19491 t19206)
(.right false 300125000000000000000000000
(.stop 127 t19489 t19757)
(.stop 159 t19489 t19758)))
(.left false 906250000000000000000000000
(.stop 159 t19494 t19206)
(.right false 300125000000000000000000000
(.stop 127 t19490 t19757)
(.stop 127 t19490 t19758))))
(.right false 300125000000000000000000000
(.stop 127 t19765 t19210)
(.stop 159 t19765 t19211)))
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.left true 1004975585937500000000000000
(.stop 127 t19498 t19206)
(.stop 95 t19499 t19206))
(.left true 1004975585937500000000000000
(.stop 159 t19496 t19206)
(.stop 95 t19497 t19206)))
(.stop 127 t19766 t19207)))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.left true 881577148437500000000000000
(.right false 300125000000000000000000000
(.stop 159 t19500 t19757)
(.stop 159 t19500 t19758))
(.right false 300125000000000000000000000
(.stop 159 t19501 t19757)
(.stop 159 t19501 t19758)))
(.right false 300125000000000000000000000
(.left true 881577148437500000000000000
(.stop 191 t19521 t19757)
(.stop 159 t19539 t19757))
(.left true 881577148437500000000000000
(.stop 191 t19521 t19758)
(.stop 159 t19539 t19758))))
(.right false 300125000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t19769 t19210)
(.stop 127 t19772 t19210))
(.left false 968750000000000000000000000
(.stop 127 t19769 t19211)
(.stop 127 t19772 t19211))))
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.left true 1004975585937500000000000000
(.right false 300125000000000000000000000
(.stop 127 t19515 t19757)
(.stop 127 t19515 t19758))
(.stop 127 t19516 t19206))
(.left true 1004975585937500000000000000
(.right false 300125000000000000000000000
(.stop 159 t19532 t19757)
(.stop 159 t19532 t19758))
(.stop 159 t19519 t19206)))
(.left false 968750000000000000000000000
(.stop 95 t19770 t19207)
(.stop 127 t19771 t19207))))))
(.left false 937500000000000000000000000
(.right false 257250000000000000000000000
(.left true 1207871093750000000000000000
(.left false 906250000000000000000000000
(.stop 95 t19547 t19174)
(.stop 127 t19548 t19174))
(.stop 63 t19543 t19174))
(.left true 1207871093750000000000000000
(.left false 906250000000000000000000000
(.stop 95 t19547 t19176)
(.stop 127 t19548 t19176))
(.stop 63 t19543 t19176)))
(.right false 257250000000000000000000000
(.left true 1207871093750000000000000000
(.left false 968750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19544 t19671)
(.stop 63 t19544 t19672))
(.right true 163750000000000000000000000
(.stop 127 t19545 t19671)
(.stop 63 t19545 t19672)))
(.stop 63 t19546 t19174))
(.left true 1207871093750000000000000000
(.left false 968750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19544 t19206)
(.stop 63 t19544 t19207))
(.right true 163750000000000000000000000
(.stop 127 t19545 t19206)
(.stop 63 t19545 t19207)))
(.stop 95 t19546 t19176))))))))
(.left true 823437500000000000000000000
(.right false 514500000000000000000000000
(.left false 875000000000000000000000000
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19408 t19185)
(.left false 812500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t19551 t19708)
(.stop 127 t19551 t19709))
(.right true 193437500000000000000000000
(.stop 95 t19411 t19708)
(.stop 127 t19411 t19709))))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19409 t19185)
(.stop 159 t19409 t19186))
(.right true 163750000000000000000000000
(.stop 127 t19410 t19185)
(.stop 191 t19410 t19186))))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19408 t19187)
(.left false 812500000000000000000000000
(.stop 159 t19551 t19188)
(.stop 159 t19411 t19188)))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19409 t19187)
(.stop 159 t19409 t19188))
(.right true 163750000000000000000000000
(.stop 127 t19410 t19187)
(.stop 159 t19410 t19188)))))
(.right false 428750000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t19398 t19185)
(.stop 159 t19398 t19186))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t19418 t19185)
(.stop 159 t19419 t19185))
(.stop 159 t19399 t19186)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 191 t19400 t19185)
(.right true 193437500000000000000000000
(.stop 127 t19400 t19708)
(.stop 127 t19400 t19709)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 191 t19413 t19185)
(.left false 843750000000000000000000000
(.stop 159 t19424 t19185)
(.stop 159 t19425 t19185)))
(.right true 193437500000000000000000000
(.stop 159 t19405 t19708)
(.stop 95 t19405 t19709)))))
(.left true 714277343750000000000000000
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.stop 191 t19398 t19187)
(.stop 191 t19398 t19188))
(.right true 163750000000000000000000000
(.stop 255 t19400 t19187)
(.right true 193437500000000000000000000
(.stop 159 t19400 t19710)
(.stop 127 t19400 t19711))))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t19418 t19187)
(.stop 191 t19419 t19187))
(.stop 191 t19399 t19188))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 191 t19413 t19187)
(.left false 843750000000000000000000000
(.stop 159 t19424 t19187)
(.stop 191 t19425 t19187)))
(.left true 767670898437500000000000000
(.stop 159 t19413 t19188)
(.stop 159 t19415 t19188)))))))
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t19560 t19185)
(.left false 937500000000000000000000000
(.stop 127 t19429 t19185)
(.stop 127 t19431 t19185)))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t19428 t19708)
(.stop 127 t19428 t19709))
(.right true 193437500000000000000000000
(.stop 127 t19429 t19708)
(.stop 127 t19429 t19709)))
(.left true 524433593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t19430 t19708)
(.stop 127 t19430 t19709))
(.right true 193437500000000000000000000
(.stop 127 t19431 t19708)
(.stop 127 t19431 t19709)))))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19560 t19187)
(.left false 937500000000000000000000000
(.stop 159 t19428 t19188)
(.stop 159 t19430 t19188)))
(.right true 163750000000000000000000000
(.stop 319 t19774 t19187)
(.left false 937500000000000000000000000
(.stop 159 t19429 t19188)
(.stop 159 t19431 t19188)))))
(.right false 428750000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 255 t19432 t19185)
(.right true 193437500000000000000000000
(.stop 159 t19432 t19708)
(.stop 127 t19432 t19709)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 255 t19458 t19185)
(.left false 906250000000000000000000000
(.stop 191 t19438 t19185)
(.stop 255 t19435 t19185)))
(.right true 193437500000000000000000000
(.stop 255 t19756 t19708)
(.stop 95 t19756 t19709))))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 191 t19452 t19185)
(.right true 193437500000000000000000000
(.stop 159 t19452 t19708)
(.stop 127 t19452 t19709)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 255 t19463 t19185)
(.left false 968750000000000000000000000
(.stop 255 t19444 t19185)
(.stop 255 t19453 t19185)))
(.right true 193437500000000000000000000
(.left true 767670898437500000000000000
(.stop 127 t19463 t19708)
(.stop 159 t19761 t19708))
(.stop 127 t19760 t19709)))))
(.left true 714277343750000000000000000
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.stop 255 t19432 t19187)
(.right true 193437500000000000000000000
(.stop 159 t19432 t19710)
(.stop 127 t19432 t19711)))
(.right true 163750000000000000000000000
(.stop 255 t19452 t19187)
(.right true 193437500000000000000000000
(.stop 159 t19452 t19710)
(.stop 127 t19452 t19711))))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 255 t19458 t19187)
(.left false 906250000000000000000000000
(.stop 191 t19438 t19187)
(.stop 191 t19435 t19187)))
(.right true 193437500000000000000000000
(.stop 255 t19756 t19710)
(.stop 127 t19756 t19711)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 255 t19463 t19187)
(.left false 968750000000000000000000000
(.stop 255 t19444 t19187)
(.stop 255 t19453 t19187)))
(.right true 193437500000000000000000000
(.left true 767670898437500000000000000
(.stop 159 t19463 t19710)
(.stop 159 t19761 t19710))
(.stop 127 t19760 t19711))))))))
(.left false 875000000000000000000000000
(.left true 614609375000000000000000000
(.right false 600250000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19408 t19221)
(.left false 812500000000000000000000000
(.stop 159 t19551 t19222)
(.stop 159 t19411 t19222)))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19409 t19221)
(.stop 159 t19409 t19222))
(.right true 163750000000000000000000000
(.stop 127 t19410 t19221)
(.stop 159 t19410 t19222))))
(.left true 524433593750000000000000000
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t19551 t19230)
(.stop 159 t19551 t19231))
(.stop 191 t19411 t19195))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19409 t19230)
(.stop 191 t19409 t19231))
(.right true 163750000000000000000000000
(.stop 127 t19410 t19230)
(.stop 159 t19410 t19231)))))
(.left true 714277343750000000000000000
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 191 t19398 t19221)
(.left true 663256835937500000000000000
(.stop 127 t19775 t19222)
(.stop 159 t19776 t19222)))
(.right true 163750000000000000000000000
(.stop 255 t19398 t19230)
(.left true 663256835937500000000000000
(.stop 127 t19775 t19231)
(.stop 159 t19776 t19231))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 255 t19400 t19221)
(.right true 193437500000000000000000000
(.stop 191 t19400 t19777)
(.stop 127 t19400 t19778)))
(.right true 163750000000000000000000000
(.stop 319 t19400 t19230)
(.left true 663256835937500000000000000
(.stop 159 t19779 t19231)
(.stop 159 t19780 t19231)))))
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 191 t19418 t19221)
(.stop 255 t19419 t19221))
(.left true 767670898437500000000000000
(.stop 159 t19418 t19222)
(.stop 127 t19419 t19222)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 191 t19418 t19230)
(.stop 319 t19419 t19230))
(.left true 767670898437500000000000000
(.stop 159 t19418 t19231)
(.stop 159 t19419 t19231))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 191 t19413 t19221)
(.left false 843750000000000000000000000
(.stop 159 t19424 t19221)
(.stop 191 t19425 t19221)))
(.left true 767670898437500000000000000
(.stop 191 t19413 t19222)
(.stop 159 t19415 t19222)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 255 t19413 t19230)
(.left false 843750000000000000000000000
(.stop 191 t19424 t19230)
(.stop 191 t19425 t19230)))
(.left true 767670898437500000000000000
(.stop 191 t19413 t19231)
(.stop 191 t19415 t19231)))))))
(.left true 614609375000000000000000000
(.right false 600250000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19560 t19221)
(.left false 937500000000000000000000000
(.stop 127 t19428 t19222)
(.stop 127 t19430 t19222)))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19429 t19221)
(.stop 159 t19429 t19222))
(.right true 163750000000000000000000000
(.stop 127 t19431 t19221)
(.stop 127 t19431 t19222))))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19560 t19230)
(.stop 191 t19560 t19231))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19429 t19230)
(.stop 159 t19429 t19231))
(.stop 159 t19431 t19195))))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.stop 255 t19432 t19221)
(.right true 193437500000000000000000000
(.stop 191 t19432 t19777)
(.stop 127 t19432 t19778)))
(.right true 163750000000000000000000000
(.stop 255 t19452 t19221)
(.right true 193437500000000000000000000
(.stop 159 t19452 t19777)
(.stop 127 t19452 t19778))))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.stop 255 t19432 t19230)
(.right true 193437500000000000000000000
(.stop 191 t19432 t19781)
(.stop 159 t19432 t19782)))
(.right true 163750000000000000000000000
(.stop 255 t19452 t19230)
(.stop 255 t19452 t19231))))
(.left false 937500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 255 t19458 t19221)
(.left false 906250000000000000000000000
(.stop 191 t19438 t19221)
(.stop 255 t19435 t19221)))
(.left true 767670898437500000000000000
(.stop 191 t19458 t19222)
(.stop 191 t19759 t19222)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 255 t19458 t19230)
(.left false 906250000000000000000000000
(.stop 191 t19438 t19230)
(.stop 255 t19435 t19230)))
(.left true 767670898437500000000000000
(.stop 191 t19458 t19231)
(.stop 191 t19759 t19231))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 255 t19463 t19221)
(.left false 968750000000000000000000000
(.stop 255 t19444 t19221)
(.stop 255 t19453 t19221)))
(.right true 193437500000000000000000000
(.stop 319 t19760 t19777)
(.stop 127 t19760 t19778)))
(.right true 163750000000000000000000000
(.left true 767670898437500000000000000
(.stop 255 t19463 t19230)
(.left false 968750000000000000000000000
(.stop 255 t19444 t19230)
(.stop 191 t19453 t19230)))
(.left true 767670898437500000000000000
(.stop 191 t19463 t19231)
(.stop 255 t19761 t19231)))))))))
(.left false 875000000000000000000000000
(.right false 514500000000000000000000000
(.left true 1070234375000000000000000000
(.left false 812500000000000000000000000
(.right false 428750000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 159 t19477 t19185)
(.stop 127 t19478 t19185))
(.stop 127 t19468 t19186))
(.right true 163750000000000000000000000
(.stop 127 t19469 t19185)
(.stop 63 t19469 t19186)))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 159 t19477 t19187)
(.stop 159 t19478 t19187))
(.stop 159 t19468 t19188))
(.left true 1004975585937500000000000000
(.stop 159 t19585 t19184)
(.stop 95 t19586 t19184))))
(.right false 428750000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.left false 843750000000000000000000000
(.stop 127 t19479 t19185)
(.stop 159 t19472 t19185))
(.left false 843750000000000000000000000
(.stop 127 t19480 t19185)
(.stop 159 t19473 t19185)))
(.left true 881577148437500000000000000
(.stop 127 t19581 t19186)
(.stop 95 t19582 t19186)))
(.right true 163750000000000000000000000
(.left true 1004975585937500000000000000
(.stop 159 t19481 t19185)
(.stop 95 t19482 t19185))
(.stop 95 t19474 t19186)))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.left false 843750000000000000000000000
(.stop 159 t19479 t19187)
(.stop 159 t19472 t19187))
(.left false 843750000000000000000000000
(.stop 127 t19480 t19187)
(.stop 159 t19473 t19187)))
(.left true 881577148437500000000000000
(.stop 127 t19581 t19188)
(.stop 127 t19582 t19188)))
(.right true 163750000000000000000000000
(.left true 1004975585937500000000000000
(.stop 159 t19481 t19187)
(.stop 127 t19482 t19187))
(.stop 95 t19474 t19188)))))
(.left false 812500000000000000000000000
(.left true 1207871093750000000000000000
(.right false 428750000000000000000000000
(.stop 63 t19486 t19183)
(.stop 63 t19486 t19184))
(.stop 47 t19487 t19655))
(.left true 1207871093750000000000000000
(.right false 428750000000000000000000000
(.stop 95 t19484 t19183)
(.stop 127 t19484 t19184))
(.stop 63 t19485 t19655))))
(.left true 1070234375000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.stop 191 t19477 t19221)
(.stop 159 t19478 t19221))
(.stop 191 t19468 t19222))
(.left true 881577148437500000000000000
(.right true 163750000000000000000000000
(.stop 255 t19477 t19230)
(.stop 127 t19477 t19231))
(.right true 163750000000000000000000000
(.stop 255 t19478 t19230)
(.stop 127 t19478 t19231))))
(.right false 600250000000000000000000000
(.left true 1004975585937500000000000000
(.right true 163750000000000000000000000
(.stop 127 t19585 t19221)
(.stop 95 t19585 t19222))
(.stop 95 t19586 t19194))
(.left true 1004975585937500000000000000
(.left false 781250000000000000000000000
(.stop 127 t19783 t19195)
(.stop 127 t19784 t19195))
(.stop 127 t19586 t19195))))
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.left false 843750000000000000000000000
(.stop 159 t19479 t19221)
(.stop 191 t19472 t19221))
(.left false 843750000000000000000000000
(.stop 159 t19480 t19221)
(.stop 159 t19473 t19221)))
(.left true 881577148437500000000000000
(.stop 159 t19581 t19222)
(.stop 127 t19582 t19222)))
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.left false 843750000000000000000000000
(.stop 159 t19479 t19230)
(.stop 191 t19472 t19230))
(.left false 843750000000000000000000000
(.stop 159 t19480 t19230)
(.stop 159 t19473 t19230)))
(.left true 881577148437500000000000000
(.stop 159 t19581 t19231)
(.stop 127 t19582 t19231))))
(.right false 600250000000000000000000000
(.left true 1004975585937500000000000000
(.right true 163750000000000000000000000
(.stop 191 t19481 t19221)
(.stop 95 t19481 t19222))
(.stop 159 t19482 t19194))
(.left true 1004975585937500000000000000
(.right true 163750000000000000000000000
(.stop 255 t19481 t19230)
(.stop 95 t19481 t19231))
(.stop 191 t19482 t19195)))))
(.left false 812500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 127 t19486 t19189)
(.stop 47 t19487 t19189))
(.left true 1207871093750000000000000000
(.right false 600250000000000000000000000
(.stop 127 t19484 t19194)
(.stop 127 t19484 t19195))
(.stop 63 t19485 t19189)))))
(.right false 514500000000000000000000000
(.left true 1070234375000000000000000000
(.right false 428750000000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.left false 906250000000000000000000000
(.stop 191 t19491 t19185)
(.stop 319 t19489 t19185))
(.left false 906250000000000000000000000
(.stop 159 t19494 t19185)
(.stop 255 t19490 t19185)))
(.left true 881577148437500000000000000
(.stop 191 t19785 t19186)
(.stop 127 t19786 t19186)))
(.right true 163750000000000000000000000
(.left true 1004975585937500000000000000
(.left false 906250000000000000000000000
(.stop 127 t19498 t19185)
(.stop 159 t19496 t19185))
(.stop 159 t19588 t19185))
(.stop 127 t19766 t19186)))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.left false 968750000000000000000000000
(.right false 385875000000000000000000000
(.stop 191 t19500 t19787)
(.stop 191 t19500 t19788))
(.right false 385875000000000000000000000
(.stop 191 t19521 t19787)
(.stop 191 t19521 t19788)))
(.left false 968750000000000000000000000
(.right false 385875000000000000000000000
(.stop 159 t19501 t19787)
(.stop 159 t19501 t19788))
(.right false 385875000000000000000000000
(.stop 191 t19539 t19787)
(.stop 191 t19539 t19788))))
(.right true 193437500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t19769 t19708)
(.stop 127 t19772 t19708))
(.stop 95 t19789 t19709)))
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.left true 1004975585937500000000000000
(.stop 255 t19515 t19185)
(.stop 127 t19516 t19185))
(.left true 1004975585937500000000000000
(.right false 385875000000000000000000000
(.stop 159 t19532 t19787)
(.stop 159 t19532 t19788))
(.stop 159 t19519 t19185)))
(.left false 968750000000000000000000000
(.stop 127 t19770 t19186)
(.stop 127 t19771 t19186)))))
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.left false 906250000000000000000000000
(.stop 191 t19491 t19187)
(.stop 255 t19489 t19187))
(.left false 906250000000000000000000000
(.stop 191 t19494 t19187)
(.stop 255 t19490 t19187)))
(.left true 881577148437500000000000000
(.stop 159 t19785 t19188)
(.stop 159 t19786 t19188)))
(.right true 163750000000000000000000000
(.left true 1004975585937500000000000000
(.left false 906250000000000000000000000
(.stop 159 t19498 t19187)
(.stop 159 t19496 t19187))
(.stop 159 t19588 t19187))
(.stop 159 t19766 t19188)))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.left false 968750000000000000000000000
(.stop 319 t19500 t19187)
(.stop 359 t19521 t19187))
(.left false 968750000000000000000000000
(.stop 255 t19501 t19187)
(.stop 255 t19539 t19187)))
(.left true 881577148437500000000000000
(.stop 255 t19790 t19188)
(.stop 191 t19791 t19188)))
(.right true 163750000000000000000000000
(.left true 1004975585937500000000000000
(.left false 968750000000000000000000000
(.stop 191 t19515 t19187)
(.stop 255 t19532 t19187))
(.left false 968750000000000000000000000
(.stop 127 t19516 t19187)
(.stop 159 t19519 t19187)))
(.left false 968750000000000000000000000
(.stop 127 t19770 t19188)
(.stop 127 t19771 t19188))))))
(.left false 937500000000000000000000000
(.left true 1207871093750000000000000000
(.right false 428750000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t19547 t19183)
(.stop 127 t19548 t19183))
(.left false 906250000000000000000000000
(.stop 95 t19547 t19184)
(.stop 127 t19548 t19184)))
(.stop 95 t19543 t19655))
(.left true 1207871093750000000000000000
(.right false 428750000000000000000000000
(.left false 968750000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t19544 t19185)
(.stop 63 t19544 t19186))
(.right true 163750000000000000000000000
(.stop 127 t19545 t19185)
(.stop 63 t19545 t19186)))
(.left false 968750000000000000000000000
(.left true 1137866210937500000000000000
(.stop 127 t19603 t19184)
(.stop 95 t19604 t19184))
(.right true 163750000000000000000000000
(.stop 127 t19545 t19187)
(.stop 95 t19545 t19188))))
(.right false 428750000000000000000000000
(.stop 95 t19546 t19183)
(.stop 95 t19546 t19184)))))
(.left true 1070234375000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.left false 906250000000000000000000000
(.stop 191 t19491 t19221)
(.stop 255 t19489 t19221))
(.left false 906250000000000000000000000
(.stop 191 t19494 t19221)
(.stop 191 t19490 t19221)))
(.left true 881577148437500000000000000
(.stop 191 t19785 t19222)
(.stop 159 t19786 t19222)))
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.left false 906250000000000000000000000
(.stop 255 t19491 t19230)
(.stop 255 t19489 t19230))
(.left false 906250000000000000000000000
(.stop 191 t19494 t19230)
(.stop 191 t19490 t19230)))
(.left true 881577148437500000000000000
(.stop 191 t19785 t19231)
(.stop 159 t19786 t19231))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 1004975585937500000000000000
(.left false 906250000000000000000000000
(.stop 159 t19498 t19221)
(.stop 159 t19496 t19221))
(.stop 159 t19588 t19221))
(.stop 159 t19766 t19222))
(.left true 1004975585937500000000000000
(.right true 163750000000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t19498 t19230)
(.stop 159 t19496 t19230))
(.stop 127 t19792 t19231))
(.left false 906250000000000000000000000
(.stop 159 t19499 t19195)
(.stop 191 t19497 t19195)))))
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.left false 968750000000000000000000000
(.stop 255 t19500 t19221)
(.stop 255 t19521 t19221))
(.left false 968750000000000000000000000
(.stop 255 t19501 t19221)
(.stop 255 t19539 t19221)))
(.left true 881577148437500000000000000
(.stop 255 t19790 t19222)
(.stop 191 t19791 t19222)))
(.right true 163750000000000000000000000
(.left true 881577148437500000000000000
(.left false 968750000000000000000000000
(.stop 255 t19500 t19230)
(.stop 255 t19521 t19230))
(.left false 968750000000000000000000000
(.stop 255 t19501 t19230)
(.stop 255 t19539 t19230)))
(.left true 881577148437500000000000000
(.stop 191 t19790 t19231)
(.stop 191 t19791 t19231))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 1004975585937500000000000000
(.left false 968750000000000000000000000
(.stop 191 t19515 t19221)
(.stop 191 t19532 t19221))
(.left false 968750000000000000000000000
(.stop 159 t19516 t19221)
(.stop 159 t19519 t19221)))
(.stop 255 t19773 t19222))
(.left true 1004975585937500000000000000
(.right true 163750000000000000000000000
(.left false 968750000000000000000000000
(.stop 191 t19515 t19230)
(.stop 191 t19532 t19230))
(.stop 159 t19793 t19231))
(.left false 968750000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t19516 t19230)
(.stop 95 t19516 t19231))
(.right true 163750000000000000000000000
(.stop 159 t19519 t19230)
(.stop 95 t19519 t19231)))))))
(.left false 937500000000000000000000000
(.left true 1207871093750000000000000000
(.right false 600250000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t19547 t19194)
(.stop 127 t19548 t19194))
(.left true 1137866210937500000000000000
(.stop 127 t19601 t19195)
(.stop 95 t19602 t19195)))
(.stop 95 t19543 t19189))
(.left true 1207871093750000000000000000
(.right false 600250000000000000000000000
(.left false 968750000000000000000000000
(.stop 191 t19544 t19194)
(.left true 1137866210937500000000000000
(.stop 127 t19549 t19194)
(.stop 95 t19550 t19194)))
(.left false 968750000000000000000000000
(.stop 159 t19544 t19195)
(.left true 1137866210937500000000000000
(.stop 127 t19549 t19195)
(.stop 95 t19550 t19195))))
(.stop 127 t19546 t19189))))))))))
(.left false 750000000000000000000000000
(.left true 2873750000000000000000000000
(.left true 2038437500000000000000000000
(.left false 625000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 31 t19605 t19654)
(.stop 23 t19606 t19654))
(.left true 1677734375000000000000000000
(.stop 47 t19605 t19664)
(.stop 23 t19606 t19664)))
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 47 t19607 t19654)
(.stop 31 t19608 t19654))
(.left true 1677734375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t19607 t19655)
(.stop 47 t19607 t19189))
(.stop 31 t19608 t19664))))
(.left false 625000000000000000000000000
(.stop 31 t19611 t19697)
(.left true 2437109375000000000000000000
(.stop 23 t19612 t19697)
(.stop 23 t19613 t19697))))
(.left true 3860937500000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t19614 t19697)
(.stop 23 t19615 t19697))
(.left false 625000000000000000000000000
(.stop 15 t19616 t19697)
(.stop 15 t19617 t19697))))
(.left true 2873750000000000000000000000
(.left true 2038437500000000000000000000
(.left false 875000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t19618 t19654)
(.stop 63 t19619 t19654))
(.stop 31 t19620 t19654))
(.left true 1677734375000000000000000000
(.right false 514500000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t19618 t19655)
(.stop 47 t19619 t19655))
(.left false 812500000000000000000000000
(.stop 47 t19618 t19189)
(.stop 47 t19619 t19189)))
(.stop 47 t19620 t19664)))
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.left false 937500000000000000000000000
(.right false 171500000000000000000000000
(.stop 47 t19621 t19638)
(.stop 47 t19621 t19652))
(.right false 171500000000000000000000000
(.stop 63 t19622 t19638)
(.left true 1511621093750000000000000000
(.stop 47 t19624 t19652)
(.stop 47 t19625 t19652))))
(.left false 937500000000000000000000000
(.stop 31 t19626 t19654)
(.stop 31 t19627 t19654)))
(.left true 1677734375000000000000000000
(.right false 514500000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t19621 t19655)
(.left true 1511621093750000000000000000
(.stop 47 t19624 t19655)
(.stop 47 t19625 t19655)))
(.left false 937500000000000000000000000
(.stop 63 t19621 t19189)
(.stop 95 t19622 t19189)))
(.left false 937500000000000000000000000
(.stop 31 t19626 t19664)
(.stop 47 t19627 t19664)))))
(.left false 875000000000000000000000000
(.left true 2437109375000000000000000000
(.stop 31 t19628 t19697)
(.stop 23 t19629 t19697))
(.left true 2437109375000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t19630 t19654)
(.stop 31 t19630 t19664))
(.stop 23 t19631 t19697))))
(.left false 875000000000000000000000000
(.left true 3860937500000000000000000000
(.stop 31 t19632 t19697)
(.stop 23 t19633 t19697))
(.left true 3860937500000000000000000000
(.left true 3348359375000000000000000000
(.stop 23 t19634 t19697)
(.stop 15 t19635 t19697))
(.left true 4411484375000000000000000000
(.stop 15 t19636 t19697)
(.stop 15 t19637 t19697))))))))

theorem tree00_ok : Route.test 92 359 60478495700374 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R037
