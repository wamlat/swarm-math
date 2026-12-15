import Subthree.CheckedTree
import Subthree.Sides.Part054
import Subthree.Sides.Part055
import Subthree.Sides.Part083
import Subthree.Sides.Part084

/-! All 594 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R014
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b0,11,0,-12,81985142,57691918265555⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨220,92,0,120⟩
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

def t05150 : Card gx false := ⟨Group083.side05150,Group083.side05150_sound⟩
def t01957 : Card gy true := ⟨Group054.side01957,Group054.side01957_sound⟩
def t05151 : Card gx false := ⟨Group083.side05151,Group083.side05151_sound⟩
def t01960 : Card gy true := ⟨Group054.side01960,Group054.side01960_sound⟩
def t05152 : Card gx false := ⟨Group083.side05152,Group083.side05152_sound⟩
def t01964 : Card gy true := ⟨Group054.side01964,Group054.side01964_sound⟩
def t01965 : Card gy true := ⟨Group054.side01965,Group054.side01965_sound⟩
def t01966 : Card gy true := ⟨Group054.side01966,Group054.side01966_sound⟩
def t05153 : Card gx false := ⟨Group083.side05153,Group083.side05153_sound⟩
def t05154 : Card gx false := ⟨Group083.side05154,Group083.side05154_sound⟩
def t05155 : Card gx false := ⟨Group083.side05155,Group083.side05155_sound⟩
def t02012 : Card gy true := ⟨Group055.side02012,Group055.side02012_sound⟩
def t05156 : Card gx false := ⟨Group083.side05156,Group083.side05156_sound⟩
def t05157 : Card gx false := ⟨Group083.side05157,Group083.side05157_sound⟩
def t01976 : Card gy true := ⟨Group055.side01976,Group055.side01976_sound⟩
def t05158 : Card gx false := ⟨Group083.side05158,Group083.side05158_sound⟩
def t05159 : Card gx false := ⟨Group083.side05159,Group083.side05159_sound⟩
def t05160 : Card gx false := ⟨Group083.side05160,Group083.side05160_sound⟩
def t01984 : Card gy true := ⟨Group055.side01984,Group055.side01984_sound⟩
def t01972 : Card gy true := ⟨Group054.side01972,Group054.side01972_sound⟩
def t01979 : Card gy true := ⟨Group055.side01979,Group055.side01979_sound⟩
def t05161 : Card gx false := ⟨Group083.side05161,Group083.side05161_sound⟩
def t01989 : Card gy true := ⟨Group055.side01989,Group055.side01989_sound⟩
def t01991 : Card gy true := ⟨Group055.side01991,Group055.side01991_sound⟩
def t05162 : Card gx false := ⟨Group083.side05162,Group083.side05162_sound⟩
def t05163 : Card gx false := ⟨Group083.side05163,Group083.side05163_sound⟩
def t05164 : Card gx false := ⟨Group083.side05164,Group083.side05164_sound⟩
def t01998 : Card gy true := ⟨Group055.side01998,Group055.side01998_sound⟩
def t05165 : Card gx false := ⟨Group083.side05165,Group083.side05165_sound⟩
def t05166 : Card gx false := ⟨Group083.side05166,Group083.side05166_sound⟩
def t05167 : Card gx false := ⟨Group083.side05167,Group083.side05167_sound⟩
def t05168 : Card gx false := ⟨Group083.side05168,Group083.side05168_sound⟩
def t01973 : Card gy true := ⟨Group055.side01973,Group055.side01973_sound⟩
def t01974 : Card gy true := ⟨Group055.side01974,Group055.side01974_sound⟩
def t05169 : Card gx false := ⟨Group083.side05169,Group083.side05169_sound⟩
def t05170 : Card gx false := ⟨Group083.side05170,Group083.side05170_sound⟩
def t01981 : Card gy true := ⟨Group055.side01981,Group055.side01981_sound⟩
def t01985 : Card gy true := ⟨Group055.side01985,Group055.side01985_sound⟩
def t05171 : Card gx false := ⟨Group083.side05171,Group083.side05171_sound⟩
def t05172 : Card gx false := ⟨Group083.side05172,Group083.side05172_sound⟩
def t05173 : Card gx false := ⟨Group083.side05173,Group083.side05173_sound⟩
def t02011 : Card gy true := ⟨Group055.side02011,Group055.side02011_sound⟩
def t05174 : Card gx false := ⟨Group083.side05174,Group083.side05174_sound⟩
def t02016 : Card gy true := ⟨Group055.side02016,Group055.side02016_sound⟩
def t05175 : Card gx false := ⟨Group083.side05175,Group083.side05175_sound⟩
def t05176 : Card gx false := ⟨Group083.side05176,Group083.side05176_sound⟩
def t05177 : Card gx false := ⟨Group083.side05177,Group083.side05177_sound⟩
def t05178 : Card gx false := ⟨Group083.side05178,Group083.side05178_sound⟩
def t05179 : Card gx false := ⟨Group083.side05179,Group083.side05179_sound⟩
def t05180 : Card gx false := ⟨Group083.side05180,Group083.side05180_sound⟩
def t05181 : Card gx false := ⟨Group083.side05181,Group083.side05181_sound⟩
def t05182 : Card gx false := ⟨Group083.side05182,Group083.side05182_sound⟩
def t05183 : Card gx false := ⟨Group083.side05183,Group083.side05183_sound⟩
def t05184 : Card gx false := ⟨Group083.side05184,Group083.side05184_sound⟩
def t05185 : Card gx false := ⟨Group083.side05185,Group083.side05185_sound⟩
def t05186 : Card gx false := ⟨Group083.side05186,Group083.side05186_sound⟩
def t05187 : Card gx false := ⟨Group083.side05187,Group083.side05187_sound⟩
def t05188 : Card gx false := ⟨Group083.side05188,Group083.side05188_sound⟩
def t05189 : Card gx false := ⟨Group083.side05189,Group083.side05189_sound⟩
def t05190 : Card gx false := ⟨Group083.side05190,Group083.side05190_sound⟩
def t05191 : Card gx false := ⟨Group083.side05191,Group083.side05191_sound⟩
def t05192 : Card gx false := ⟨Group083.side05192,Group083.side05192_sound⟩
def t05193 : Card gx false := ⟨Group083.side05193,Group083.side05193_sound⟩
def t05194 : Card gx false := ⟨Group083.side05194,Group083.side05194_sound⟩
def t05195 : Card gx false := ⟨Group083.side05195,Group083.side05195_sound⟩
def t05196 : Card gx false := ⟨Group083.side05196,Group083.side05196_sound⟩
def t05197 : Card gx false := ⟨Group083.side05197,Group083.side05197_sound⟩
def t05198 : Card gx false := ⟨Group083.side05198,Group083.side05198_sound⟩
def t05199 : Card gx false := ⟨Group083.side05199,Group083.side05199_sound⟩
def t05200 : Card gx false := ⟨Group083.side05200,Group083.side05200_sound⟩
def t05201 : Card gx false := ⟨Group083.side05201,Group083.side05201_sound⟩
def t05202 : Card gx false := ⟨Group083.side05202,Group083.side05202_sound⟩
def t05203 : Card gx false := ⟨Group083.side05203,Group083.side05203_sound⟩
def t05204 : Card gx false := ⟨Group083.side05204,Group083.side05204_sound⟩
def t05205 : Card gx false := ⟨Group083.side05205,Group083.side05205_sound⟩
def t05206 : Card gx false := ⟨Group083.side05206,Group083.side05206_sound⟩
def t05207 : Card gx false := ⟨Group083.side05207,Group083.side05207_sound⟩
def t05208 : Card gx false := ⟨Group083.side05208,Group083.side05208_sound⟩
def t05209 : Card gx false := ⟨Group083.side05209,Group083.side05209_sound⟩
def t05210 : Card gx false := ⟨Group083.side05210,Group083.side05210_sound⟩
def t05211 : Card gx false := ⟨Group083.side05211,Group083.side05211_sound⟩
def t05212 : Card gx false := ⟨Group083.side05212,Group083.side05212_sound⟩
def t05213 : Card gx false := ⟨Group083.side05213,Group083.side05213_sound⟩
def t05214 : Card gx false := ⟨Group083.side05214,Group083.side05214_sound⟩
def t05215 : Card gx false := ⟨Group083.side05215,Group083.side05215_sound⟩
def t05216 : Card gx false := ⟨Group083.side05216,Group083.side05216_sound⟩
def t05217 : Card gx false := ⟨Group083.side05217,Group083.side05217_sound⟩
def t05218 : Card gx false := ⟨Group083.side05218,Group083.side05218_sound⟩
def t05219 : Card gx false := ⟨Group083.side05219,Group083.side05219_sound⟩
def t05220 : Card gx false := ⟨Group083.side05220,Group083.side05220_sound⟩
def t05221 : Card gx false := ⟨Group083.side05221,Group083.side05221_sound⟩
def t05222 : Card gx false := ⟨Group083.side05222,Group083.side05222_sound⟩
def t05223 : Card gx false := ⟨Group083.side05223,Group083.side05223_sound⟩
def t01962 : Card gy true := ⟨Group054.side01962,Group054.side01962_sound⟩
def t01963 : Card gy true := ⟨Group054.side01963,Group054.side01963_sound⟩
def t05224 : Card gx false := ⟨Group083.side05224,Group083.side05224_sound⟩
def t05225 : Card gx false := ⟨Group083.side05225,Group083.side05225_sound⟩
def t05226 : Card gx false := ⟨Group083.side05226,Group083.side05226_sound⟩
def t05227 : Card gx false := ⟨Group083.side05227,Group083.side05227_sound⟩
def t05228 : Card gx false := ⟨Group083.side05228,Group083.side05228_sound⟩
def t05229 : Card gx false := ⟨Group083.side05229,Group083.side05229_sound⟩
def t05230 : Card gx false := ⟨Group083.side05230,Group083.side05230_sound⟩
def t05231 : Card gx false := ⟨Group083.side05231,Group083.side05231_sound⟩
def t05232 : Card gx false := ⟨Group083.side05232,Group083.side05232_sound⟩
def t05233 : Card gx false := ⟨Group083.side05233,Group083.side05233_sound⟩
def t05234 : Card gx false := ⟨Group083.side05234,Group083.side05234_sound⟩
def t05235 : Card gx false := ⟨Group083.side05235,Group083.side05235_sound⟩
def t05236 : Card gx false := ⟨Group083.side05236,Group083.side05236_sound⟩
def t05237 : Card gx false := ⟨Group083.side05237,Group083.side05237_sound⟩
def t05238 : Card gx false := ⟨Group083.side05238,Group083.side05238_sound⟩
def t05239 : Card gx false := ⟨Group083.side05239,Group083.side05239_sound⟩
def t05240 : Card gx false := ⟨Group083.side05240,Group083.side05240_sound⟩
def t05241 : Card gx false := ⟨Group083.side05241,Group083.side05241_sound⟩
def t05242 : Card gx false := ⟨Group083.side05242,Group083.side05242_sound⟩
def t05243 : Card gx false := ⟨Group083.side05243,Group083.side05243_sound⟩
def t05244 : Card gx false := ⟨Group083.side05244,Group083.side05244_sound⟩
def t05245 : Card gx false := ⟨Group083.side05245,Group083.side05245_sound⟩
def t05246 : Card gx false := ⟨Group083.side05246,Group083.side05246_sound⟩
def t05247 : Card gx false := ⟨Group083.side05247,Group083.side05247_sound⟩
def t05248 : Card gx false := ⟨Group083.side05248,Group083.side05248_sound⟩
def t05249 : Card gx false := ⟨Group083.side05249,Group083.side05249_sound⟩
def t05250 : Card gx false := ⟨Group083.side05250,Group083.side05250_sound⟩
def t05251 : Card gx false := ⟨Group083.side05251,Group083.side05251_sound⟩
def t05252 : Card gx false := ⟨Group083.side05252,Group083.side05252_sound⟩
def t05253 : Card gx false := ⟨Group083.side05253,Group083.side05253_sound⟩
def t05254 : Card gx false := ⟨Group083.side05254,Group083.side05254_sound⟩
def t05255 : Card gx false := ⟨Group083.side05255,Group083.side05255_sound⟩
def t05256 : Card gx false := ⟨Group083.side05256,Group083.side05256_sound⟩
def t05257 : Card gx false := ⟨Group083.side05257,Group083.side05257_sound⟩
def t05258 : Card gx false := ⟨Group083.side05258,Group083.side05258_sound⟩
def t05259 : Card gx false := ⟨Group083.side05259,Group083.side05259_sound⟩
def t05260 : Card gx false := ⟨Group083.side05260,Group083.side05260_sound⟩
def t05261 : Card gx false := ⟨Group083.side05261,Group083.side05261_sound⟩
def t05262 : Card gx false := ⟨Group083.side05262,Group083.side05262_sound⟩
def t05263 : Card gx false := ⟨Group083.side05263,Group083.side05263_sound⟩
def t05264 : Card gx false := ⟨Group083.side05264,Group083.side05264_sound⟩
def t05265 : Card gx false := ⟨Group083.side05265,Group083.side05265_sound⟩
def t05266 : Card gx false := ⟨Group083.side05266,Group083.side05266_sound⟩
def t05267 : Card gx false := ⟨Group083.side05267,Group083.side05267_sound⟩
def t05268 : Card gx false := ⟨Group083.side05268,Group083.side05268_sound⟩
def t05269 : Card gx false := ⟨Group083.side05269,Group083.side05269_sound⟩
def t05270 : Card gx false := ⟨Group083.side05270,Group083.side05270_sound⟩
def t05271 : Card gx false := ⟨Group083.side05271,Group083.side05271_sound⟩
def t05272 : Card gx false := ⟨Group083.side05272,Group083.side05272_sound⟩
def t05273 : Card gx false := ⟨Group083.side05273,Group083.side05273_sound⟩
def t05274 : Card gx false := ⟨Group083.side05274,Group083.side05274_sound⟩
def t05275 : Card gx false := ⟨Group083.side05275,Group083.side05275_sound⟩
def t05276 : Card gx false := ⟨Group083.side05276,Group083.side05276_sound⟩
def t05277 : Card gx false := ⟨Group083.side05277,Group083.side05277_sound⟩
def t05278 : Card gx false := ⟨Group083.side05278,Group083.side05278_sound⟩
def t05279 : Card gx false := ⟨Group083.side05279,Group083.side05279_sound⟩
def t05280 : Card gx false := ⟨Group083.side05280,Group083.side05280_sound⟩
def t05281 : Card gx false := ⟨Group083.side05281,Group083.side05281_sound⟩
def t05282 : Card gx false := ⟨Group083.side05282,Group083.side05282_sound⟩
def t05283 : Card gx false := ⟨Group083.side05283,Group083.side05283_sound⟩
def t05284 : Card gx false := ⟨Group083.side05284,Group083.side05284_sound⟩
def t05285 : Card gx false := ⟨Group083.side05285,Group083.side05285_sound⟩
def t05286 : Card gx false := ⟨Group083.side05286,Group083.side05286_sound⟩
def t05287 : Card gx false := ⟨Group083.side05287,Group083.side05287_sound⟩
def t05288 : Card gx false := ⟨Group083.side05288,Group083.side05288_sound⟩
def t05289 : Card gx false := ⟨Group083.side05289,Group083.side05289_sound⟩
def t05290 : Card gx false := ⟨Group083.side05290,Group083.side05290_sound⟩
def t05291 : Card gx false := ⟨Group083.side05291,Group083.side05291_sound⟩
def t05292 : Card gx false := ⟨Group083.side05292,Group083.side05292_sound⟩
def t05293 : Card gx false := ⟨Group083.side05293,Group083.side05293_sound⟩
def t05294 : Card gx false := ⟨Group083.side05294,Group083.side05294_sound⟩
def t05295 : Card gx false := ⟨Group083.side05295,Group083.side05295_sound⟩
def t05296 : Card gx false := ⟨Group083.side05296,Group083.side05296_sound⟩
def t05297 : Card gx false := ⟨Group083.side05297,Group083.side05297_sound⟩
def t05298 : Card gx false := ⟨Group083.side05298,Group083.side05298_sound⟩
def t05299 : Card gx false := ⟨Group083.side05299,Group083.side05299_sound⟩
def t05300 : Card gx false := ⟨Group083.side05300,Group083.side05300_sound⟩
def t05301 : Card gx false := ⟨Group083.side05301,Group083.side05301_sound⟩
def t05302 : Card gx false := ⟨Group083.side05302,Group083.side05302_sound⟩
def t05303 : Card gx false := ⟨Group083.side05303,Group083.side05303_sound⟩
def t05304 : Card gx false := ⟨Group083.side05304,Group083.side05304_sound⟩
def t05305 : Card gx false := ⟨Group083.side05305,Group083.side05305_sound⟩
def t05306 : Card gx false := ⟨Group083.side05306,Group083.side05306_sound⟩
def t05307 : Card gx false := ⟨Group083.side05307,Group083.side05307_sound⟩
def t05308 : Card gx false := ⟨Group083.side05308,Group083.side05308_sound⟩
def t05309 : Card gx false := ⟨Group083.side05309,Group083.side05309_sound⟩
def t05310 : Card gx false := ⟨Group084.side05310,Group084.side05310_sound⟩
def t05311 : Card gx false := ⟨Group084.side05311,Group084.side05311_sound⟩
def t05312 : Card gx false := ⟨Group084.side05312,Group084.side05312_sound⟩
def t05313 : Card gx false := ⟨Group084.side05313,Group084.side05313_sound⟩
def t05314 : Card gx false := ⟨Group084.side05314,Group084.side05314_sound⟩
def t05315 : Card gx false := ⟨Group084.side05315,Group084.side05315_sound⟩
def t05316 : Card gx false := ⟨Group084.side05316,Group084.side05316_sound⟩
def t05317 : Card gx false := ⟨Group084.side05317,Group084.side05317_sound⟩
def t05318 : Card gx false := ⟨Group084.side05318,Group084.side05318_sound⟩
def t05319 : Card gx false := ⟨Group084.side05319,Group084.side05319_sound⟩
def t05320 : Card gx false := ⟨Group084.side05320,Group084.side05320_sound⟩
def t05321 : Card gx false := ⟨Group084.side05321,Group084.side05321_sound⟩
def t05322 : Card gx false := ⟨Group084.side05322,Group084.side05322_sound⟩
def t05323 : Card gx false := ⟨Group084.side05323,Group084.side05323_sound⟩
def t05324 : Card gx false := ⟨Group084.side05324,Group084.side05324_sound⟩
def t05325 : Card gx false := ⟨Group084.side05325,Group084.side05325_sound⟩
def t05326 : Card gx false := ⟨Group084.side05326,Group084.side05326_sound⟩
def t05327 : Card gx false := ⟨Group084.side05327,Group084.side05327_sound⟩
def t05328 : Card gx false := ⟨Group084.side05328,Group084.side05328_sound⟩
def t05329 : Card gx false := ⟨Group084.side05329,Group084.side05329_sound⟩
def t05330 : Card gx false := ⟨Group084.side05330,Group084.side05330_sound⟩
def t05331 : Card gx false := ⟨Group084.side05331,Group084.side05331_sound⟩
def t05332 : Card gx false := ⟨Group084.side05332,Group084.side05332_sound⟩
def t05333 : Card gx false := ⟨Group084.side05333,Group084.side05333_sound⟩
def t05334 : Card gx false := ⟨Group084.side05334,Group084.side05334_sound⟩
def t05335 : Card gx false := ⟨Group084.side05335,Group084.side05335_sound⟩
def t05336 : Card gx false := ⟨Group084.side05336,Group084.side05336_sound⟩
def t05337 : Card gx false := ⟨Group084.side05337,Group084.side05337_sound⟩
def t05338 : Card gx false := ⟨Group084.side05338,Group084.side05338_sound⟩
def t05339 : Card gx false := ⟨Group084.side05339,Group084.side05339_sound⟩
def t05340 : Card gx false := ⟨Group084.side05340,Group084.side05340_sound⟩
def t05341 : Card gx false := ⟨Group084.side05341,Group084.side05341_sound⟩
def t05342 : Card gx false := ⟨Group084.side05342,Group084.side05342_sound⟩
def t05343 : Card gx false := ⟨Group084.side05343,Group084.side05343_sound⟩
def t05344 : Card gx false := ⟨Group084.side05344,Group084.side05344_sound⟩
def t05345 : Card gx false := ⟨Group084.side05345,Group084.side05345_sound⟩
def t05346 : Card gx false := ⟨Group084.side05346,Group084.side05346_sound⟩
def t05347 : Card gx false := ⟨Group084.side05347,Group084.side05347_sound⟩
def t05348 : Card gx false := ⟨Group084.side05348,Group084.side05348_sound⟩
def t05349 : Card gx false := ⟨Group084.side05349,Group084.side05349_sound⟩
def t05350 : Card gx false := ⟨Group084.side05350,Group084.side05350_sound⟩
def t05351 : Card gx false := ⟨Group084.side05351,Group084.side05351_sound⟩
def t05352 : Card gx false := ⟨Group084.side05352,Group084.side05352_sound⟩
def t05353 : Card gx false := ⟨Group084.side05353,Group084.side05353_sound⟩
def t05354 : Card gx false := ⟨Group084.side05354,Group084.side05354_sound⟩
def t05355 : Card gx false := ⟨Group084.side05355,Group084.side05355_sound⟩
def t05356 : Card gx false := ⟨Group084.side05356,Group084.side05356_sound⟩
def t05357 : Card gx false := ⟨Group084.side05357,Group084.side05357_sound⟩
def t05358 : Card gx false := ⟨Group084.side05358,Group084.side05358_sound⟩
def t05359 : Card gx false := ⟨Group084.side05359,Group084.side05359_sound⟩
def t05360 : Card gx false := ⟨Group084.side05360,Group084.side05360_sound⟩
def t05361 : Card gx false := ⟨Group084.side05361,Group084.side05361_sound⟩
def t05362 : Card gx false := ⟨Group084.side05362,Group084.side05362_sound⟩
def t05363 : Card gx false := ⟨Group084.side05363,Group084.side05363_sound⟩
def t05364 : Card gx false := ⟨Group084.side05364,Group084.side05364_sound⟩
def t05365 : Card gx false := ⟨Group084.side05365,Group084.side05365_sound⟩
def t05366 : Card gx false := ⟨Group084.side05366,Group084.side05366_sound⟩
def t05367 : Card gx false := ⟨Group084.side05367,Group084.side05367_sound⟩
def t05368 : Card gx false := ⟨Group084.side05368,Group084.side05368_sound⟩
def t05369 : Card gx false := ⟨Group084.side05369,Group084.side05369_sound⟩
def t05370 : Card gx false := ⟨Group084.side05370,Group084.side05370_sound⟩
def t05371 : Card gx false := ⟨Group084.side05371,Group084.side05371_sound⟩
def t05372 : Card gx false := ⟨Group084.side05372,Group084.side05372_sound⟩
def t05373 : Card gx false := ⟨Group084.side05373,Group084.side05373_sound⟩
def t05374 : Card gx false := ⟨Group084.side05374,Group084.side05374_sound⟩
def t05375 : Card gx false := ⟨Group084.side05375,Group084.side05375_sound⟩
def t05376 : Card gx false := ⟨Group084.side05376,Group084.side05376_sound⟩
def t05377 : Card gx false := ⟨Group084.side05377,Group084.side05377_sound⟩
def t05378 : Card gx false := ⟨Group084.side05378,Group084.side05378_sound⟩
def t05379 : Card gx false := ⟨Group084.side05379,Group084.side05379_sound⟩
def t05380 : Card gx false := ⟨Group084.side05380,Group084.side05380_sound⟩
def t05381 : Card gx false := ⟨Group084.side05381,Group084.side05381_sound⟩
def t05382 : Card gx false := ⟨Group084.side05382,Group084.side05382_sound⟩
def t05383 : Card gx false := ⟨Group084.side05383,Group084.side05383_sound⟩
def t05384 : Card gx false := ⟨Group084.side05384,Group084.side05384_sound⟩
def t05385 : Card gx false := ⟨Group084.side05385,Group084.side05385_sound⟩
def t05386 : Card gx false := ⟨Group084.side05386,Group084.side05386_sound⟩
def t05387 : Card gx false := ⟨Group084.side05387,Group084.side05387_sound⟩
def t05388 : Card gx false := ⟨Group084.side05388,Group084.side05388_sound⟩
def t05389 : Card gx false := ⟨Group084.side05389,Group084.side05389_sound⟩
def t05390 : Card gx false := ⟨Group084.side05390,Group084.side05390_sound⟩
def t05391 : Card gx false := ⟨Group084.side05391,Group084.side05391_sound⟩

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 625000000000000000000000000
(.left false 250000000000000000000000000
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.left false 125000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 47 t05150 t01957)
(.left true 9765625000000000000000000
(.stop 47 t05151 t01960)
(.stop 63 t05152 t01960)))
(.right true 6875000000000000000000000
(.stop 47 t05150 t01964)
(.right true 23203125000000000000000000
(.stop 47 t05150 t01965)
(.stop 47 t05150 t01966))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 47 t05153 t01957)
(.left true 9765625000000000000000000
(.stop 47 t05154 t01960)
(.stop 63 t05155 t01960)))
(.right true 6875000000000000000000000
(.stop 47 t05153 t01964)
(.left true 9765625000000000000000000
(.stop 47 t05154 t02012)
(.left false 187500000000000000000000000
(.stop 63 t05156 t02012)
(.stop 63 t05157 t02012))))))
(.left false 125000000000000000000000000
(.right false 249000000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t05151 t01976)
(.left false 62500000000000000000000000
(.stop 63 t05158 t01976)
(.left true 32958984375000000000000000
(.stop 63 t05159 t01976)
(.stop 47 t05160 t01976))))
(.left true 9765625000000000000000000
(.stop 63 t05151 t01984)
(.stop 63 t05152 t01984)))
(.right false 249000000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t05154 t01976)
(.left false 187500000000000000000000000
(.right true 6875000000000000000000000
(.stop 47 t05156 t01972)
(.stop 63 t05156 t01979))
(.right true 6875000000000000000000000
(.stop 47 t05157 t01972)
(.stop 63 t05157 t01979))))
(.left true 9765625000000000000000000
(.stop 63 t05154 t01984)
(.left false 187500000000000000000000000
(.stop 63 t05156 t01984)
(.stop 63 t05157 t01984))))))
(.left true 263671875000000000000000000
(.left false 125000000000000000000000000
(.right false 166000000000000000000000000
(.stop 63 t05161 t01989)
(.stop 63 t05161 t01991))
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.stop 47 t05162 t01989)
(.stop 47 t05163 t01989))
(.left true 152587890625000000000000000
(.stop 47 t05162 t01991)
(.stop 47 t05163 t01991))))
(.left false 125000000000000000000000000
(.stop 63 t05164 t01998)
(.left true 418701171875000000000000000
(.stop 47 t05165 t01998)
(.stop 47 t05166 t01998)))))
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.stop 47 t05167 t01957)
(.stop 63 t05167 t01960))
(.right true 6875000000000000000000000
(.stop 47 t05168 t01957)
(.stop 63 t05168 t01960)))
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.stop 47 t05167 t01964)
(.right true 23203125000000000000000000
(.stop 47 t05167 t01965)
(.stop 47 t05167 t01966)))
(.right true 6875000000000000000000000
(.stop 47 t05168 t01964)
(.stop 63 t05168 t02012))))
(.right false 249000000000000000000000000
(.left false 375000000000000000000000000
(.right true 6875000000000000000000000
(.stop 47 t05167 t01972)
(.right true 23203125000000000000000000
(.stop 47 t05167 t01973)
(.stop 47 t05167 t01974)))
(.right true 6875000000000000000000000
(.stop 47 t05168 t01972)
(.stop 63 t05168 t01979)))
(.left false 375000000000000000000000000
(.left true 9765625000000000000000000
(.stop 63 t05169 t01984)
(.right true 6875000000000000000000000
(.stop 47 t05170 t01981)
(.stop 63 t05170 t01985)))
(.stop 63 t05168 t01984))))
(.left true 263671875000000000000000000
(.left false 375000000000000000000000000
(.right false 166000000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t05171 t01989)
(.stop 47 t05172 t01989))
(.left true 152587890625000000000000000
(.right false 249000000000000000000000000
(.stop 63 t05171 t01976)
(.stop 63 t05171 t01984))
(.stop 47 t05172 t01991)))
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t05173 t02011)
(.stop 63 t05174 t02011))
(.left true 152587890625000000000000000
(.stop 63 t05173 t02016)
(.stop 63 t05174 t02016)))
(.right false 249000000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t05173 t01976)
(.stop 63 t05174 t01976))
(.left true 152587890625000000000000000
(.stop 63 t05173 t01984)
(.stop 63 t05174 t01984)))))
(.left false 375000000000000000000000000
(.left true 418701171875000000000000000
(.stop 47 t05175 t01998)
(.stop 47 t05176 t01998))
(.left true 418701171875000000000000000
(.right false 166000000000000000000000000
(.stop 63 t05177 t01989)
(.stop 63 t05177 t01991))
(.stop 63 t05178 t01998))))))
(.left true 2109375000000000000000000000
(.left false 250000000000000000000000000
(.left true 1220703125000000000000000000
(.left false 125000000000000000000000000
(.left true 889892578125000000000000000
(.stop 47 t05179 t01998)
(.stop 47 t05180 t01998))
(.left true 889892578125000000000000000
(.stop 47 t05181 t01998)
(.stop 47 t05182 t01998)))
(.left true 1624755859375000000000000000
(.left false 125000000000000000000000000
(.stop 31 t05183 t01998)
(.stop 31 t05184 t01998))
(.left false 125000000000000000000000000
(.stop 31 t05185 t01998)
(.stop 31 t05186 t01998))))
(.left true 1220703125000000000000000000
(.left false 375000000000000000000000000
(.left true 889892578125000000000000000
(.stop 47 t05187 t01998)
(.stop 47 t05188 t01998))
(.left true 889892578125000000000000000
(.stop 63 t05189 t01998)
(.left true 1046600341796875000000000000
(.stop 47 t05190 t01998)
(.stop 47 t05191 t01998))))
(.left false 375000000000000000000000000
(.left true 1624755859375000000000000000
(.stop 47 t05192 t01998)
(.stop 47 t05193 t01998))
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.stop 47 t05194 t01998)
(.stop 47 t05195 t01998))
(.left true 1856536865234375000000000000
(.stop 47 t05196 t01998)
(.stop 31 t05197 t01998))))))
(.left true 3349609375000000000000000000
(.left false 250000000000000000000000000
(.left true 2681884765625000000000000000
(.left false 125000000000000000000000000
(.stop 31 t05198 t01998)
(.stop 31 t05199 t01998))
(.stop 31 t05200 t01998))
(.left true 2681884765625000000000000000
(.left false 375000000000000000000000000
(.stop 31 t05201 t01998)
(.stop 47 t05202 t01998))
(.left false 375000000000000000000000000
(.stop 23 t05203 t01998)
(.stop 23 t05204 t01998))))
(.left false 250000000000000000000000000
(.left true 4119873046875000000000000000
(.stop 23 t05205 t01998)
(.stop 23 t05206 t01998))
(.left true 4119873046875000000000000000
(.left false 375000000000000000000000000
(.stop 23 t05207 t01998)
(.stop 23 t05208 t01998))
(.left false 375000000000000000000000000
(.stop 15 t05209 t01998)
(.stop 15 t05210 t01998)))))))
(.left true 625000000000000000000000000
(.left false 750000000000000000000000000
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 47 t05211 t01957)
(.stop 63 t05211 t01960))
(.right true 6875000000000000000000000
(.stop 47 t05211 t01964)
(.stop 63 t05211 t02012)))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 47 t05211 t01972)
(.stop 63 t05211 t01979))
(.stop 63 t05211 t01984)))
(.left true 263671875000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left false 625000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05212 t01957)
(.stop 63 t05212 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05213 t01957)
(.stop 63 t05213 t01960)))
(.left false 625000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05212 t01964)
(.left true 152587890625000000000000000
(.stop 63 t05214 t02012)
(.stop 63 t05215 t02012)))
(.right true 6875000000000000000000000
(.stop 63 t05213 t01964)
(.right true 23203125000000000000000000
(.stop 63 t05213 t01965)
(.stop 63 t05213 t01966)))))
(.right false 249000000000000000000000000
(.left false 625000000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t05214 t01976)
(.stop 63 t05215 t01976))
(.right true 6875000000000000000000000
(.stop 63 t05213 t01972)
(.left true 152587890625000000000000000
(.stop 63 t05216 t01979)
(.stop 63 t05217 t01979))))
(.left false 625000000000000000000000000
(.left true 152587890625000000000000000
(.stop 63 t05214 t01984)
(.stop 63 t05215 t01984))
(.left true 152587890625000000000000000
(.stop 63 t05216 t01984)
(.stop 63 t05217 t01984)))))
(.left false 625000000000000000000000000
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.stop 63 t05218 t01989)
(.stop 63 t05219 t01989))
(.left true 418701171875000000000000000
(.stop 63 t05218 t01991)
(.stop 63 t05219 t01991)))
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.stop 63 t05220 t02011)
(.stop 63 t05220 t02016))
(.right false 83000000000000000000000000
(.stop 63 t05221 t02011)
(.stop 63 t05221 t02016)))
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.stop 63 t05220 t01976)
(.stop 63 t05220 t01984))
(.right false 249000000000000000000000000
(.stop 63 t05221 t01976)
(.stop 63 t05221 t01984)))))))
(.left true 78125000000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 47 t05222 t01957)
(.stop 63 t05222 t01960))
(.right true 6875000000000000000000000
(.stop 47 t05222 t01964)
(.stop 63 t05222 t02012)))
(.right false 249000000000000000000000000
(.stop 63 t05222 t01976)
(.stop 63 t05222 t01984)))
(.left true 263671875000000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05223 t01957)
(.right true 23203125000000000000000000
(.stop 63 t05223 t01962)
(.stop 63 t05223 t01963)))
(.right true 6875000000000000000000000
(.stop 63 t05223 t01964)
(.right true 23203125000000000000000000
(.stop 63 t05223 t01965)
(.stop 63 t05223 t01966))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05223 t01972)
(.right true 23203125000000000000000000
(.stop 63 t05223 t01973)
(.stop 63 t05223 t01974)))
(.left true 152587890625000000000000000
(.stop 63 t05224 t01984)
(.stop 63 t05225 t01984))))
(.right false 166000000000000000000000000
(.left true 418701171875000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05226 t01957)
(.left false 875000000000000000000000000
(.stop 63 t05227 t01960)
(.stop 63 t05228 t01960)))
(.right true 6875000000000000000000000
(.stop 63 t05226 t01964)
(.left false 875000000000000000000000000
(.stop 63 t05227 t02012)
(.stop 63 t05228 t02012))))
(.left false 875000000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05229 t01957)
(.stop 63 t05229 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05229 t01964)
(.stop 63 t05229 t02012)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05230 t01957)
(.stop 63 t05230 t01960))
(.right true 6875000000000000000000000
(.stop 63 t05230 t01964)
(.stop 63 t05230 t02012)))))
(.left true 418701171875000000000000000
(.right false 249000000000000000000000000
(.left false 875000000000000000000000000
(.stop 63 t05227 t01976)
(.stop 63 t05228 t01976))
(.left false 875000000000000000000000000
(.stop 63 t05227 t01984)
(.stop 63 t05228 t01984)))
(.left false 875000000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05229 t01972)
(.stop 63 t05229 t01979))
(.stop 63 t05229 t01984))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 63 t05230 t01972)
(.stop 63 t05230 t01979))
(.stop 95 t05230 t01984))))))))
(.left false 750000000000000000000000000
(.left true 2109375000000000000000000000
(.left true 1220703125000000000000000000
(.left false 625000000000000000000000000
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.stop 63 t05231 t01989)
(.stop 63 t05231 t01991))
(.left true 1046600341796875000000000000
(.stop 47 t05232 t01998)
(.stop 63 t05233 t01998)))
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.left true 749664306640625000000000000
(.stop 63 t05234 t01989)
(.stop 63 t05235 t01989))
(.left true 749664306640625000000000000
(.stop 63 t05234 t01991)
(.stop 63 t05235 t01991)))
(.left true 1046600341796875000000000000
(.right false 166000000000000000000000000
(.stop 63 t05236 t01989)
(.stop 63 t05236 t01991))
(.right false 166000000000000000000000000
(.left false 687500000000000000000000000
(.stop 47 t05237 t01989)
(.stop 63 t05238 t01989))
(.left false 687500000000000000000000000
(.stop 47 t05237 t01991)
(.stop 63 t05238 t01991))))))
(.left false 625000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 562500000000000000000000000
(.stop 47 t05239 t01998)
(.stop 47 t05240 t01998))
(.left false 562500000000000000000000000
(.stop 47 t05241 t01998)
(.stop 47 t05242 t01998)))
(.left true 1856536865234375000000000000
(.left false 562500000000000000000000000
(.stop 31 t05243 t01998)
(.stop 47 t05244 t01998))
(.stop 47 t05245 t01998)))
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 687500000000000000000000000
(.stop 63 t05246 t01998)
(.right false 166000000000000000000000000
(.stop 95 t05247 t01989)
(.stop 95 t05247 t01991)))
(.left false 687500000000000000000000000
(.stop 63 t05248 t01998)
(.right false 166000000000000000000000000
(.stop 95 t05249 t01989)
(.stop 95 t05249 t01991))))
(.left true 1856536865234375000000000000
(.left false 687500000000000000000000000
(.stop 47 t05250 t01998)
(.left true 1738071441650390625000000000
(.stop 63 t05251 t01998)
(.stop 47 t05252 t01998)))
(.left false 687500000000000000000000000
(.stop 47 t05253 t01998)
(.stop 47 t05254 t01998))))))
(.left true 3349609375000000000000000000
(.left false 625000000000000000000000000
(.left true 2681884765625000000000000000
(.left true 2384185791015625000000000000
(.stop 31 t05255 t01998)
(.stop 23 t05256 t01998))
(.stop 31 t05257 t01998))
(.left true 2681884765625000000000000000
(.left true 2384185791015625000000000000
(.left false 687500000000000000000000000
(.stop 31 t05258 t01998)
(.stop 31 t05259 t01998))
(.stop 31 t05260 t01998))
(.left true 3003387451171875000000000000
(.stop 23 t05261 t01998)
(.stop 23 t05262 t01998))))
(.left true 4119873046875000000000000000
(.left false 625000000000000000000000000
(.stop 23 t05263 t01998)
(.stop 23 t05264 t01998))
(.left false 625000000000000000000000000
(.stop 15 t05265 t01998)
(.stop 15 t05266 t01998)))))
(.left true 2109375000000000000000000000
(.left true 1220703125000000000000000000
(.left false 875000000000000000000000000
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 749664306640625000000000000
(.stop 63 t05267 t02011)
(.stop 63 t05268 t02011))
(.left true 749664306640625000000000000
(.stop 63 t05267 t02016)
(.stop 63 t05268 t02016)))
(.right false 249000000000000000000000000
(.left true 749664306640625000000000000
(.stop 63 t05267 t01976)
(.stop 63 t05268 t01976))
(.left true 749664306640625000000000000
(.stop 63 t05267 t01984)
(.stop 63 t05268 t01984))))
(.right false 166000000000000000000000000
(.left true 1046600341796875000000000000
(.right false 83000000000000000000000000
(.stop 95 t05269 t02011)
(.stop 95 t05269 t02016))
(.left false 812500000000000000000000000
(.stop 95 t05270 t01989)
(.right false 83000000000000000000000000
(.stop 95 t05271 t02011)
(.stop 95 t05271 t02016))))
(.left true 1046600341796875000000000000
(.right false 249000000000000000000000000
(.stop 95 t05269 t01976)
(.stop 95 t05269 t01984))
(.left false 812500000000000000000000000
(.stop 95 t05270 t01991)
(.right false 249000000000000000000000000
(.stop 95 t05271 t01976)
(.stop 95 t05271 t01984))))))
(.left true 889892578125000000000000000
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 749664306640625000000000000
(.stop 63 t05272 t02011)
(.stop 95 t05273 t02011))
(.right true 6875000000000000000000000
(.left true 749664306640625000000000000
(.stop 63 t05272 t01964)
(.stop 63 t05273 t01964))
(.left true 749664306640625000000000000
(.stop 63 t05272 t02012)
(.stop 63 t05273 t02012))))
(.right false 249000000000000000000000000
(.left true 749664306640625000000000000
(.stop 63 t05272 t01976)
(.stop 95 t05273 t01976))
(.left true 749664306640625000000000000
(.stop 63 t05272 t01984)
(.stop 95 t05273 t01984))))
(.right false 166000000000000000000000000
(.left true 1046600341796875000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t05274 t01957)
(.stop 95 t05274 t01960))
(.right true 6875000000000000000000000
(.stop 95 t05274 t01964)
(.left false 937500000000000000000000000
(.stop 63 t05275 t02012)
(.stop 63 t05276 t02012))))
(.left false 937500000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t05277 t01957)
(.stop 95 t05277 t01960))
(.right true 6875000000000000000000000
(.stop 95 t05277 t01964)
(.stop 95 t05277 t02012)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t05278 t01957)
(.stop 95 t05278 t01960))
(.right true 6875000000000000000000000
(.stop 95 t05278 t01964)
(.stop 127 t05278 t02012)))))
(.left true 1046600341796875000000000000
(.right false 249000000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t05275 t01976)
(.stop 95 t05276 t01976))
(.stop 127 t05274 t01984))
(.left false 937500000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t05277 t01976)
(.stop 95 t05277 t01984))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t05278 t01972)
(.stop 95 t05278 t01979))
(.stop 127 t05278 t01984)))))))
(.left false 875000000000000000000000000
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.left false 812500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1314563751220703125000000000
(.stop 63 t05279 t01989)
(.stop 95 t05280 t01989))
(.left true 1314563751220703125000000000
(.stop 63 t05279 t01991)
(.stop 95 t05280 t01991)))
(.right false 166000000000000000000000000
(.right false 83000000000000000000000000
(.left true 1314563751220703125000000000
(.stop 95 t05281 t02011)
(.stop 95 t05282 t02011))
(.left true 1314563751220703125000000000
(.stop 95 t05281 t02016)
(.stop 95 t05282 t02016)))
(.right false 249000000000000000000000000
(.left true 1314563751220703125000000000
(.stop 95 t05281 t01976)
(.stop 95 t05282 t01976))
(.left true 1314563751220703125000000000
(.stop 95 t05281 t01984)
(.stop 95 t05282 t01984)))))
(.left false 812500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1516475677490234375000000000
(.stop 95 t05283 t01989)
(.stop 95 t05284 t01989))
(.left true 1516475677490234375000000000
(.stop 95 t05283 t01991)
(.stop 95 t05284 t01991)))
(.right false 166000000000000000000000000
(.left true 1516475677490234375000000000
(.right false 83000000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t05285 t02011)
(.stop 95 t05286 t02011))
(.left false 843750000000000000000000000
(.stop 95 t05285 t02016)
(.stop 95 t05286 t02016)))
(.left false 843750000000000000000000000
(.stop 95 t05287 t01989)
(.right false 83000000000000000000000000
(.stop 95 t05288 t02011)
(.stop 95 t05288 t02016))))
(.left true 1516475677490234375000000000
(.right false 249000000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t05285 t01976)
(.stop 95 t05286 t01976))
(.stop 159 t05289 t01984))
(.left false 843750000000000000000000000
(.stop 95 t05287 t01991)
(.right false 249000000000000000000000000
(.stop 95 t05288 t01976)
(.stop 95 t05288 t01984)))))))
(.left true 1856536865234375000000000000
(.left false 812500000000000000000000000
(.left true 1738071441650390625000000000
(.right false 166000000000000000000000000
(.stop 95 t05290 t01989)
(.stop 95 t05290 t01991))
(.right false 166000000000000000000000000
(.stop 63 t05291 t01989)
(.stop 63 t05291 t01991)))
(.right false 166000000000000000000000000
(.left true 1738071441650390625000000000
(.left false 843750000000000000000000000
(.stop 95 t05292 t01989)
(.stop 127 t05293 t01989))
(.left false 843750000000000000000000000
(.stop 63 t05294 t01989)
(.stop 95 t05295 t01989)))
(.left true 1738071441650390625000000000
(.left false 843750000000000000000000000
(.stop 95 t05292 t01991)
(.right false 249000000000000000000000000
(.stop 95 t05293 t01976)
(.stop 95 t05293 t01984)))
(.left false 843750000000000000000000000
(.stop 63 t05294 t01991)
(.stop 95 t05295 t01991)))))
(.left false 812500000000000000000000000
(.left true 1980266571044921875000000000
(.stop 63 t05296 t01998)
(.stop 47 t05297 t01998))
(.left true 1980266571044921875000000000
(.right false 166000000000000000000000000
(.stop 95 t05298 t01989)
(.stop 95 t05298 t01991))
(.stop 63 t05299 t01998)))))
(.left true 1624755859375000000000000000
(.left true 1413116455078125000000000000
(.right false 166000000000000000000000000
(.left false 937500000000000000000000000
(.right false 83000000000000000000000000
(.left true 1314563751220703125000000000
(.stop 95 t05300 t02011)
(.right true 6875000000000000000000000
(.stop 127 t05301 t01957)
(.stop 95 t05301 t01960)))
(.left true 1314563751220703125000000000
(.stop 95 t05300 t02016)
(.right true 6875000000000000000000000
(.stop 127 t05301 t01964)
(.stop 95 t05301 t02012))))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1314563751220703125000000000
(.stop 95 t05302 t01957)
(.stop 159 t05303 t01957))
(.left true 1314563751220703125000000000
(.stop 95 t05302 t01960)
(.left false 968750000000000000000000000
(.stop 95 t05304 t01960)
(.stop 95 t05305 t01960))))
(.right true 6875000000000000000000000
(.left true 1314563751220703125000000000
(.stop 95 t05302 t01964)
(.stop 159 t05303 t01964))
(.left true 1314563751220703125000000000
(.stop 95 t05302 t02012)
(.right true 23203125000000000000000000
(.stop 127 t05303 t01965)
(.stop 95 t05303 t01966))))))
(.left false 937500000000000000000000000
(.right false 249000000000000000000000000
(.left true 1314563751220703125000000000
(.stop 95 t05300 t01976)
(.right true 6875000000000000000000000
(.stop 127 t05301 t01972)
(.stop 95 t05301 t01979)))
(.left true 1314563751220703125000000000
(.stop 95 t05300 t01984)
(.stop 127 t05301 t01984)))
(.right false 249000000000000000000000000
(.left true 1314563751220703125000000000
(.stop 127 t05302 t01976)
(.right true 6875000000000000000000000
(.stop 127 t05303 t01972)
(.left false 968750000000000000000000000
(.stop 95 t05304 t01979)
(.stop 95 t05305 t01979))))
(.left true 1314563751220703125000000000
(.stop 127 t05302 t01984)
(.left false 968750000000000000000000000
(.stop 127 t05304 t01984)
(.stop 127 t05305 t01984))))))
(.left false 937500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1516475677490234375000000000
(.right false 83000000000000000000000000
(.left false 906250000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t05306 t01957)
(.stop 95 t05306 t01960))
(.right true 6875000000000000000000000
(.stop 127 t05307 t01957)
(.stop 95 t05307 t01960)))
(.left false 906250000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t05306 t01964)
(.stop 95 t05306 t02012))
(.right true 6875000000000000000000000
(.stop 127 t05307 t01964)
(.stop 95 t05307 t02012))))
(.right false 83000000000000000000000000
(.left false 906250000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t05308 t01957)
(.stop 95 t05308 t01960))
(.right true 6875000000000000000000000
(.stop 159 t05309 t01957)
(.stop 95 t05309 t01960)))
(.left false 906250000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t05308 t01964)
(.stop 95 t05308 t02012))
(.right true 6875000000000000000000000
(.stop 159 t05309 t01964)
(.stop 95 t05309 t02012)))))
(.left true 1516475677490234375000000000
(.right false 249000000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t05306 t01976)
(.right true 6875000000000000000000000
(.stop 127 t05307 t01972)
(.stop 95 t05307 t01979)))
(.left false 906250000000000000000000000
(.stop 127 t05306 t01984)
(.stop 159 t05307 t01984)))
(.right false 249000000000000000000000000
(.left false 906250000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t05308 t01972)
(.stop 95 t05308 t01979))
(.right true 6875000000000000000000000
(.stop 159 t05309 t01972)
(.stop 95 t05309 t01979)))
(.left false 906250000000000000000000000
(.stop 159 t05308 t01984)
(.left true 1569993495941162109375000000
(.stop 127 t05310 t01984)
(.stop 159 t05311 t01984))))))
(.right false 166000000000000000000000000
(.left true 1516475677490234375000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t05312 t01957)
(.stop 159 t05313 t01957))
(.left false 968750000000000000000000000
(.stop 127 t05312 t01960)
(.right true 23203125000000000000000000
(.stop 95 t05313 t01962)
(.stop 63 t05313 t01963))))
(.right true 6875000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t05312 t01964)
(.stop 191 t05313 t01964))
(.left false 968750000000000000000000000
(.stop 159 t05312 t02012)
(.right true 23203125000000000000000000
(.stop 127 t05313 t01965)
(.stop 95 t05313 t01966)))))
(.right false 83000000000000000000000000
(.left false 968750000000000000000000000
(.right true 6875000000000000000000000
(.left true 1569993495941162109375000000
(.stop 127 t05314 t01957)
(.stop 159 t05315 t01957))
(.right true 23203125000000000000000000
(.stop 95 t05316 t01962)
(.stop 63 t05316 t01963)))
(.right true 6875000000000000000000000
(.left true 1569993495941162109375000000
(.stop 159 t05317 t01957)
(.left false 984375000000000000000000000
(.stop 159 t05318 t01957)
(.stop 159 t05319 t01957)))
(.right true 23203125000000000000000000
(.stop 127 t05320 t01962)
(.stop 63 t05320 t01963))))
(.left false 968750000000000000000000000
(.right true 6875000000000000000000000
(.left true 1569993495941162109375000000
(.stop 127 t05314 t01964)
(.stop 159 t05315 t01964))
(.right true 23203125000000000000000000
(.stop 127 t05316 t01965)
(.stop 63 t05316 t01966)))
(.right true 6875000000000000000000000
(.left true 1569993495941162109375000000
(.stop 159 t05317 t01964)
(.left false 984375000000000000000000000
(.stop 159 t05318 t01964)
(.stop 191 t05319 t01964)))
(.right true 23203125000000000000000000
(.stop 159 t05320 t01965)
(.stop 63 t05320 t01966))))))
(.left true 1516475677490234375000000000
(.right false 249000000000000000000000000
(.left false 968750000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t05312 t01972)
(.stop 127 t05312 t01979))
(.right true 6875000000000000000000000
(.stop 159 t05313 t01972)
(.right true 23203125000000000000000000
(.stop 127 t05313 t01973)
(.stop 95 t05313 t01974))))
(.left false 968750000000000000000000000
(.right true 6875000000000000000000000
(.stop 127 t05312 t01981)
(.stop 127 t05312 t01985))
(.right true 6875000000000000000000000
(.stop 159 t05313 t01981)
(.stop 127 t05313 t01985))))
(.right false 249000000000000000000000000
(.left false 968750000000000000000000000
(.right true 6875000000000000000000000
(.left true 1569993495941162109375000000
(.stop 127 t05314 t01972)
(.stop 159 t05315 t01972))
(.right true 23203125000000000000000000
(.stop 127 t05316 t01973)
(.stop 63 t05316 t01974)))
(.right true 6875000000000000000000000
(.left true 1569993495941162109375000000
(.stop 159 t05317 t01972)
(.left false 984375000000000000000000000
(.stop 159 t05318 t01972)
(.stop 159 t05319 t01972)))
(.right true 23203125000000000000000000
(.stop 159 t05320 t01973)
(.stop 95 t05320 t01974))))
(.left false 968750000000000000000000000
(.right true 6875000000000000000000000
(.left true 1569993495941162109375000000
(.stop 127 t05314 t01981)
(.stop 159 t05315 t01981))
(.stop 127 t05316 t01985))
(.right true 6875000000000000000000000
(.left true 1569993495941162109375000000
(.stop 159 t05317 t01981)
(.stop 319 t05321 t01981))
(.left true 1569993495941162109375000000
(.stop 127 t05317 t01985)
(.stop 127 t05321 t01985)))))))))
(.left true 1856536865234375000000000000
(.left false 937500000000000000000000000
(.right false 166000000000000000000000000
(.left true 1738071441650390625000000000
(.left false 906250000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 95 t05322 t01957)
(.stop 95 t05322 t01960))
(.right true 6875000000000000000000000
(.stop 95 t05322 t01964)
(.stop 95 t05322 t02012)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t05323 t01957)
(.stop 95 t05323 t01960))
(.right true 6875000000000000000000000
(.stop 159 t05323 t01964)
(.stop 95 t05323 t02012))))
(.left false 906250000000000000000000000
(.right false 83000000000000000000000000
(.stop 127 t05324 t02011)
(.stop 127 t05324 t02016))
(.right false 83000000000000000000000000
(.left true 1796653270721435546875000000
(.right true 6875000000000000000000000
(.stop 95 t05325 t01957)
(.stop 95 t05325 t01960))
(.stop 95 t05326 t02011))
(.right true 6875000000000000000000000
(.stop 159 t05327 t01964)
(.stop 95 t05327 t02012)))))
(.left true 1738071441650390625000000000
(.left false 906250000000000000000000000
(.right false 249000000000000000000000000
(.stop 159 t05322 t01976)
(.stop 127 t05322 t01984))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.stop 159 t05323 t01972)
(.stop 95 t05323 t01979))
(.left true 1680777072906494140625000000
(.stop 159 t05328 t01984)
(.stop 159 t05329 t01984))))
(.left false 906250000000000000000000000
(.right false 249000000000000000000000000
(.stop 95 t05324 t01976)
(.stop 95 t05324 t01984))
(.right false 249000000000000000000000000
(.left true 1796653270721435546875000000
(.stop 159 t05325 t01976)
(.stop 95 t05326 t01976))
(.left true 1796653270721435546875000000
(.stop 127 t05325 t01984)
(.stop 95 t05326 t01984))))))
(.right false 166000000000000000000000000
(.left true 1738071441650390625000000000
(.left false 968750000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1680777072906494140625000000
(.stop 191 t05330 t01957)
(.stop 159 t05331 t01957))
(.stop 127 t05332 t01960))
(.right true 6875000000000000000000000
(.left true 1680777072906494140625000000
(.stop 191 t05330 t01964)
(.stop 159 t05331 t01964))
(.stop 255 t05332 t02012)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1680777072906494140625000000
(.left false 984375000000000000000000000
(.stop 159 t05333 t01957)
(.left true 1652608215808868408203125000
(.stop 159 t05334 t01957)
(.stop 159 t05335 t01957)))
(.left false 984375000000000000000000000
(.stop 159 t05336 t01957)
(.stop 255 t05337 t01957)))
(.right true 23203125000000000000000000
(.stop 127 t05338 t01962)
(.stop 63 t05338 t01963)))
(.right true 6875000000000000000000000
(.left true 1680777072906494140625000000
(.left false 984375000000000000000000000
(.stop 159 t05333 t01964)
(.stop 255 t05339 t01964))
(.left false 984375000000000000000000000
(.stop 159 t05336 t01964)
(.stop 255 t05337 t01964)))
(.right true 23203125000000000000000000
(.stop 127 t05338 t01965)
(.stop 63 t05338 t01966)))))
(.left false 968750000000000000000000000
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1796653270721435546875000000
(.stop 159 t05340 t01957)
(.stop 127 t05341 t01957))
(.stop 95 t05342 t01960))
(.right true 6875000000000000000000000
(.left true 1796653270721435546875000000
(.stop 159 t05340 t01964)
(.stop 127 t05341 t01964))
(.stop 95 t05342 t02012)))
(.right false 83000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1796653270721435546875000000
(.left false 984375000000000000000000000
(.stop 159 t05343 t01957)
(.stop 191 t05344 t01957))
(.left false 984375000000000000000000000
(.stop 127 t05345 t01957)
(.stop 127 t05346 t01957)))
(.left true 1796653270721435546875000000
(.stop 95 t05347 t01960)
(.stop 95 t05348 t01960)))
(.right true 6875000000000000000000000
(.left true 1796653270721435546875000000
(.left false 984375000000000000000000000
(.stop 159 t05343 t01964)
(.stop 255 t05344 t01964))
(.left false 984375000000000000000000000
(.stop 127 t05345 t01964)
(.stop 127 t05346 t01964)))
(.left true 1796653270721435546875000000
(.stop 127 t05347 t02012)
(.stop 95 t05348 t02012))))))
(.left true 1738071441650390625000000000
(.left false 968750000000000000000000000
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1680777072906494140625000000
(.stop 159 t05330 t01972)
(.stop 159 t05331 t01972))
(.stop 127 t05332 t01979))
(.left true 1680777072906494140625000000
(.right true 6875000000000000000000000
(.stop 159 t05330 t01981)
(.stop 95 t05330 t01985))
(.right true 6875000000000000000000000
(.stop 159 t05331 t01981)
(.stop 95 t05331 t01985))))
(.right false 249000000000000000000000000
(.right true 6875000000000000000000000
(.left true 1680777072906494140625000000
(.left false 984375000000000000000000000
(.stop 159 t05333 t01972)
(.stop 255 t05339 t01972))
(.left false 984375000000000000000000000
(.stop 159 t05336 t01972)
(.stop 255 t05337 t01972)))
(.left true 1680777072906494140625000000
(.stop 159 t05349 t01979)
(.stop 127 t05350 t01979)))
(.left true 1680777072906494140625000000
(.right true 6875000000000000000000000
(.left false 984375000000000000000000000
(.stop 159 t05333 t01981)
(.stop 255 t05339 t01981))
(.stop 127 t05349 t01985))
(.right true 6875000000000000000000000
(.left false 984375000000000000000000000
(.stop 159 t05336 t01981)
(.stop 191 t05337 t01981))
(.stop 127 t05350 t01985)))))
(.left false 968750000000000000000000000
(.right false 249000000000000000000000000
(.left true 1796653270721435546875000000
(.right true 6875000000000000000000000
(.stop 159 t05340 t01972)
(.stop 95 t05340 t01979))
(.right true 6875000000000000000000000
(.stop 127 t05341 t01972)
(.stop 95 t05341 t01979)))
(.left true 1796653270721435546875000000
(.right true 6875000000000000000000000
(.stop 159 t05340 t01981)
(.stop 95 t05340 t01985))
(.left false 953125000000000000000000000
(.stop 95 t05351 t01984)
(.stop 127 t05352 t01984))))
(.right false 249000000000000000000000000
(.left true 1796653270721435546875000000
(.right true 6875000000000000000000000
(.left false 984375000000000000000000000
(.stop 159 t05343 t01972)
(.stop 191 t05344 t01972))
(.stop 127 t05347 t01979))
(.right true 6875000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t05345 t01972)
(.stop 127 t05346 t01972))
(.stop 95 t05348 t01979)))
(.left true 1796653270721435546875000000
(.right true 6875000000000000000000000
(.left false 984375000000000000000000000
(.stop 159 t05343 t01981)
(.stop 191 t05344 t01981))
(.stop 95 t05347 t01985))
(.left false 984375000000000000000000000
(.stop 191 t05345 t01984)
(.right true 6875000000000000000000000
(.stop 127 t05346 t01981)
(.stop 95 t05346 t01985)))))))))
(.left false 937500000000000000000000000
(.left true 1980266571044921875000000000
(.right false 166000000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t05353 t01989)
(.right false 83000000000000000000000000
(.stop 95 t05354 t02011)
(.stop 95 t05354 t02016)))
(.left false 906250000000000000000000000
(.stop 95 t05353 t01991)
(.right false 249000000000000000000000000
(.stop 95 t05354 t01976)
(.stop 95 t05354 t01984))))
(.left false 906250000000000000000000000
(.stop 63 t05355 t01998)
(.stop 95 t05356 t01998)))
(.left true 1980266571044921875000000000
(.right false 166000000000000000000000000
(.left false 968750000000000000000000000
(.right false 83000000000000000000000000
(.left true 1917736530303955078125000000
(.stop 127 t05357 t02011)
(.stop 95 t05358 t02011))
(.left true 1917736530303955078125000000
(.stop 127 t05357 t02016)
(.stop 95 t05358 t02016)))
(.right false 83000000000000000000000000
(.left true 1917736530303955078125000000
(.right true 6875000000000000000000000
(.stop 127 t05359 t01957)
(.stop 95 t05359 t01960))
(.stop 127 t05360 t02011))
(.left true 1917736530303955078125000000
(.right true 6875000000000000000000000
(.stop 127 t05359 t01964)
(.stop 95 t05359 t02012))
(.stop 127 t05360 t02016))))
(.left false 968750000000000000000000000
(.right false 249000000000000000000000000
(.left true 1917736530303955078125000000
(.stop 95 t05357 t01976)
(.stop 95 t05358 t01976))
(.left true 1917736530303955078125000000
(.stop 95 t05357 t01984)
(.stop 95 t05358 t01984)))
(.right false 249000000000000000000000000
(.left true 1917736530303955078125000000
(.right true 6875000000000000000000000
(.stop 127 t05359 t01972)
(.stop 95 t05359 t01979))
(.stop 95 t05360 t01976))
(.left true 1917736530303955078125000000
(.left false 984375000000000000000000000
(.stop 95 t05361 t01984)
(.stop 127 t05362 t01984))
(.stop 95 t05360 t01984)))))
(.left false 968750000000000000000000000
(.right false 166000000000000000000000000
(.stop 95 t05363 t01989)
(.stop 95 t05363 t01991))
(.right false 166000000000000000000000000
(.left true 2044141292572021484375000000
(.stop 95 t05364 t01989)
(.stop 63 t05365 t01989))
(.right false 249000000000000000000000000
(.stop 95 t05366 t01976)
(.stop 95 t05366 t01984))))))))))
(.left true 3349609375000000000000000000
(.left false 875000000000000000000000000
(.left true 2681884765625000000000000000
(.left true 2384185791015625000000000000
(.left false 812500000000000000000000000
(.stop 47 t05367 t01998)
(.stop 63 t05368 t01998))
(.left false 812500000000000000000000000
(.stop 31 t05369 t01998)
(.stop 31 t05370 t01998)))
(.left true 3003387451171875000000000000
(.stop 31 t05371 t01998)
(.stop 23 t05372 t01998)))
(.left true 2681884765625000000000000000
(.left false 937500000000000000000000000
(.left true 2384185791015625000000000000
(.left true 2243976593017578125000000000
(.stop 63 t05373 t01998)
(.stop 47 t05374 t01998))
(.stop 47 t05375 t01998))
(.left true 2384185791015625000000000000
(.left true 2243976593017578125000000000
(.left false 968750000000000000000000000
(.stop 47 t05376 t01998)
(.stop 63 t05377 t01998))
(.stop 47 t05378 t01998))
(.stop 47 t05379 t01998)))
(.left false 937500000000000000000000000
(.left true 3003387451171875000000000000
(.stop 23 t05380 t01998)
(.stop 23 t05381 t01998))
(.left true 3003387451171875000000000000
(.stop 31 t05382 t01998)
(.stop 23 t05383 t01998)))))
(.left false 875000000000000000000000000
(.left true 4119873046875000000000000000
(.left true 3721466064453125000000000000
(.stop 23 t05384 t01998)
(.stop 15 t05385 t01998))
(.left true 4545745849609375000000000000
(.stop 15 t05386 t01998)
(.stop 15 t05387 t01998)))
(.left true 4119873046875000000000000000
(.left false 937500000000000000000000000
(.stop 23 t05388 t01998)
(.stop 47 t05389 t01998))
(.left false 937500000000000000000000000
(.stop 15 t05390 t01998)
(.stop 23 t05391 t01998)))))))))

theorem tree00_ok : Route.test 92 359 57691918265555 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  have ha : i = false := hi.resolve_right (by norm_num [wide,row,Band.L])
  have hb : j = false := hj.resolve_right (by norm_num [narrow,row,Band.L])
  subst i j
  exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R014
