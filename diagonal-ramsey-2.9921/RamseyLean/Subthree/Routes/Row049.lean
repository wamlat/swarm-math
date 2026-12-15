import Subthree.CheckedTree
import Subthree.Sides.Part314
import Subthree.Sides.Part315
import Subthree.Sides.Part316
import Subthree.Sides.Part317
import Subthree.Sides.Part318
import Subthree.Sides.Part319

/-! All 2892 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R049
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b3,12,9,3,86871887,61130661128479⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨240,92,30,0⟩
def gy : Grid := ⟨180,92,0,0⟩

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

def t25128 : Card gx false := ⟨Group314.side25128,Group314.side25128_sound⟩
def t25129 : Card gy true := ⟨Group314.side25129,Group314.side25129_sound⟩
def t25130 : Card gx false := ⟨Group314.side25130,Group314.side25130_sound⟩
def t25131 : Card gy true := ⟨Group314.side25131,Group314.side25131_sound⟩
def t25132 : Card gx false := ⟨Group314.side25132,Group314.side25132_sound⟩
def t25133 : Card gy true := ⟨Group314.side25133,Group314.side25133_sound⟩
def t25134 : Card gy true := ⟨Group314.side25134,Group314.side25134_sound⟩
def t25135 : Card gx false := ⟨Group314.side25135,Group314.side25135_sound⟩
def t25136 : Card gx false := ⟨Group314.side25136,Group314.side25136_sound⟩
def t25137 : Card gy true := ⟨Group314.side25137,Group314.side25137_sound⟩
def t25138 : Card gy true := ⟨Group314.side25138,Group314.side25138_sound⟩
def t25139 : Card gy true := ⟨Group314.side25139,Group314.side25139_sound⟩
def t25140 : Card gy true := ⟨Group314.side25140,Group314.side25140_sound⟩
def t25141 : Card gy true := ⟨Group314.side25141,Group314.side25141_sound⟩
def t25142 : Card gy true := ⟨Group314.side25142,Group314.side25142_sound⟩
def t25143 : Card gy true := ⟨Group314.side25143,Group314.side25143_sound⟩
def t25144 : Card gy true := ⟨Group314.side25144,Group314.side25144_sound⟩
def t25145 : Card gy true := ⟨Group314.side25145,Group314.side25145_sound⟩
def t25146 : Card gy true := ⟨Group314.side25146,Group314.side25146_sound⟩
def t25147 : Card gx false := ⟨Group314.side25147,Group314.side25147_sound⟩
def t25148 : Card gx false := ⟨Group314.side25148,Group314.side25148_sound⟩
def t25149 : Card gy true := ⟨Group314.side25149,Group314.side25149_sound⟩
def t25150 : Card gy true := ⟨Group314.side25150,Group314.side25150_sound⟩
def t25151 : Card gx false := ⟨Group314.side25151,Group314.side25151_sound⟩
def t25152 : Card gx false := ⟨Group314.side25152,Group314.side25152_sound⟩
def t25153 : Card gy true := ⟨Group314.side25153,Group314.side25153_sound⟩
def t25154 : Card gy true := ⟨Group314.side25154,Group314.side25154_sound⟩
def t25155 : Card gx false := ⟨Group314.side25155,Group314.side25155_sound⟩
def t25156 : Card gy true := ⟨Group314.side25156,Group314.side25156_sound⟩
def t25157 : Card gy true := ⟨Group314.side25157,Group314.side25157_sound⟩
def t25158 : Card gx false := ⟨Group314.side25158,Group314.side25158_sound⟩
def t25159 : Card gx false := ⟨Group314.side25159,Group314.side25159_sound⟩
def t25160 : Card gx false := ⟨Group314.side25160,Group314.side25160_sound⟩
def t25161 : Card gx false := ⟨Group314.side25161,Group314.side25161_sound⟩
def t25162 : Card gx false := ⟨Group314.side25162,Group314.side25162_sound⟩
def t25163 : Card gx false := ⟨Group314.side25163,Group314.side25163_sound⟩
def t25164 : Card gx false := ⟨Group314.side25164,Group314.side25164_sound⟩
def t25165 : Card gx false := ⟨Group314.side25165,Group314.side25165_sound⟩
def t25166 : Card gx false := ⟨Group314.side25166,Group314.side25166_sound⟩
def t25167 : Card gx false := ⟨Group314.side25167,Group314.side25167_sound⟩
def t25168 : Card gx false := ⟨Group314.side25168,Group314.side25168_sound⟩
def t25169 : Card gy true := ⟨Group314.side25169,Group314.side25169_sound⟩
def t25170 : Card gy true := ⟨Group314.side25170,Group314.side25170_sound⟩
def t25171 : Card gx false := ⟨Group314.side25171,Group314.side25171_sound⟩
def t25172 : Card gx false := ⟨Group314.side25172,Group314.side25172_sound⟩
def t25173 : Card gx false := ⟨Group315.side25173,Group315.side25173_sound⟩
def t25174 : Card gx false := ⟨Group315.side25174,Group315.side25174_sound⟩
def t25175 : Card gy true := ⟨Group315.side25175,Group315.side25175_sound⟩
def t25176 : Card gy true := ⟨Group315.side25176,Group315.side25176_sound⟩
def t25177 : Card gx false := ⟨Group315.side25177,Group315.side25177_sound⟩
def t25178 : Card gx false := ⟨Group315.side25178,Group315.side25178_sound⟩
def t25179 : Card gx false := ⟨Group315.side25179,Group315.side25179_sound⟩
def t25180 : Card gx false := ⟨Group315.side25180,Group315.side25180_sound⟩
def t25181 : Card gx false := ⟨Group315.side25181,Group315.side25181_sound⟩
def t25182 : Card gx false := ⟨Group315.side25182,Group315.side25182_sound⟩
def t25183 : Card gx false := ⟨Group315.side25183,Group315.side25183_sound⟩
def t25184 : Card gy true := ⟨Group315.side25184,Group315.side25184_sound⟩
def t25185 : Card gy true := ⟨Group315.side25185,Group315.side25185_sound⟩
def t25186 : Card gy true := ⟨Group315.side25186,Group315.side25186_sound⟩
def t25187 : Card gy true := ⟨Group315.side25187,Group315.side25187_sound⟩
def t25188 : Card gy true := ⟨Group315.side25188,Group315.side25188_sound⟩
def t25189 : Card gy true := ⟨Group315.side25189,Group315.side25189_sound⟩
def t25190 : Card gy true := ⟨Group315.side25190,Group315.side25190_sound⟩
def t25191 : Card gy true := ⟨Group315.side25191,Group315.side25191_sound⟩
def t25192 : Card gy true := ⟨Group315.side25192,Group315.side25192_sound⟩
def t25193 : Card gy true := ⟨Group315.side25193,Group315.side25193_sound⟩
def t25194 : Card gy true := ⟨Group315.side25194,Group315.side25194_sound⟩
def t25195 : Card gx false := ⟨Group315.side25195,Group315.side25195_sound⟩
def t25196 : Card gx false := ⟨Group315.side25196,Group315.side25196_sound⟩
def t25197 : Card gx false := ⟨Group315.side25197,Group315.side25197_sound⟩
def t25198 : Card gx false := ⟨Group315.side25198,Group315.side25198_sound⟩
def t25199 : Card gx false := ⟨Group315.side25199,Group315.side25199_sound⟩
def t25200 : Card gx false := ⟨Group315.side25200,Group315.side25200_sound⟩
def t25201 : Card gy true := ⟨Group315.side25201,Group315.side25201_sound⟩
def t25202 : Card gy true := ⟨Group315.side25202,Group315.side25202_sound⟩
def t25203 : Card gy true := ⟨Group315.side25203,Group315.side25203_sound⟩
def t25204 : Card gy true := ⟨Group315.side25204,Group315.side25204_sound⟩
def t25205 : Card gx false := ⟨Group315.side25205,Group315.side25205_sound⟩
def t25206 : Card gx false := ⟨Group315.side25206,Group315.side25206_sound⟩
def t25207 : Card gx false := ⟨Group315.side25207,Group315.side25207_sound⟩
def t25208 : Card gx false := ⟨Group315.side25208,Group315.side25208_sound⟩
def t25209 : Card gy true := ⟨Group315.side25209,Group315.side25209_sound⟩
def t25210 : Card gy true := ⟨Group315.side25210,Group315.side25210_sound⟩
def t25211 : Card gx false := ⟨Group315.side25211,Group315.side25211_sound⟩
def t25212 : Card gx false := ⟨Group315.side25212,Group315.side25212_sound⟩
def t25213 : Card gx false := ⟨Group315.side25213,Group315.side25213_sound⟩
def t25214 : Card gx false := ⟨Group315.side25214,Group315.side25214_sound⟩
def t25215 : Card gx false := ⟨Group315.side25215,Group315.side25215_sound⟩
def t25216 : Card gx false := ⟨Group315.side25216,Group315.side25216_sound⟩
def t25217 : Card gy true := ⟨Group315.side25217,Group315.side25217_sound⟩
def t25218 : Card gx false := ⟨Group315.side25218,Group315.side25218_sound⟩
def t25219 : Card gx false := ⟨Group315.side25219,Group315.side25219_sound⟩
def t25220 : Card gx false := ⟨Group315.side25220,Group315.side25220_sound⟩
def t25221 : Card gx false := ⟨Group315.side25221,Group315.side25221_sound⟩
def t25222 : Card gx false := ⟨Group315.side25222,Group315.side25222_sound⟩
def t25223 : Card gx false := ⟨Group315.side25223,Group315.side25223_sound⟩
def t25224 : Card gx false := ⟨Group315.side25224,Group315.side25224_sound⟩
def t25225 : Card gx false := ⟨Group315.side25225,Group315.side25225_sound⟩
def t25226 : Card gx false := ⟨Group315.side25226,Group315.side25226_sound⟩
def t25227 : Card gx false := ⟨Group315.side25227,Group315.side25227_sound⟩
def t25228 : Card gy true := ⟨Group315.side25228,Group315.side25228_sound⟩
def t25229 : Card gx false := ⟨Group315.side25229,Group315.side25229_sound⟩
def t25230 : Card gx false := ⟨Group315.side25230,Group315.side25230_sound⟩
def t25231 : Card gx false := ⟨Group315.side25231,Group315.side25231_sound⟩
def t25232 : Card gy true := ⟨Group315.side25232,Group315.side25232_sound⟩
def t25233 : Card gy true := ⟨Group315.side25233,Group315.side25233_sound⟩
def t25234 : Card gx false := ⟨Group315.side25234,Group315.side25234_sound⟩
def t25235 : Card gx false := ⟨Group315.side25235,Group315.side25235_sound⟩
def t25236 : Card gx false := ⟨Group315.side25236,Group315.side25236_sound⟩
def t25237 : Card gx false := ⟨Group315.side25237,Group315.side25237_sound⟩
def t25238 : Card gx false := ⟨Group315.side25238,Group315.side25238_sound⟩
def t25239 : Card gx false := ⟨Group315.side25239,Group315.side25239_sound⟩
def t25240 : Card gx false := ⟨Group315.side25240,Group315.side25240_sound⟩
def t25241 : Card gx false := ⟨Group315.side25241,Group315.side25241_sound⟩
def t25242 : Card gx false := ⟨Group315.side25242,Group315.side25242_sound⟩
def t25243 : Card gx false := ⟨Group315.side25243,Group315.side25243_sound⟩
def t25244 : Card gx false := ⟨Group315.side25244,Group315.side25244_sound⟩
def t25245 : Card gx false := ⟨Group315.side25245,Group315.side25245_sound⟩
def t25246 : Card gx false := ⟨Group315.side25246,Group315.side25246_sound⟩
def t25247 : Card gx false := ⟨Group315.side25247,Group315.side25247_sound⟩
def t25248 : Card gx false := ⟨Group315.side25248,Group315.side25248_sound⟩
def t25249 : Card gx false := ⟨Group315.side25249,Group315.side25249_sound⟩
def t25250 : Card gx false := ⟨Group315.side25250,Group315.side25250_sound⟩
def t25251 : Card gx false := ⟨Group315.side25251,Group315.side25251_sound⟩
def t25252 : Card gx false := ⟨Group315.side25252,Group315.side25252_sound⟩
def t25253 : Card gx false := ⟨Group315.side25253,Group315.side25253_sound⟩
def t25254 : Card gx false := ⟨Group315.side25254,Group315.side25254_sound⟩
def t25255 : Card gx false := ⟨Group315.side25255,Group315.side25255_sound⟩
def t25256 : Card gx false := ⟨Group315.side25256,Group315.side25256_sound⟩
def t25257 : Card gx false := ⟨Group315.side25257,Group315.side25257_sound⟩
def t25258 : Card gx false := ⟨Group315.side25258,Group315.side25258_sound⟩
def t25259 : Card gx false := ⟨Group315.side25259,Group315.side25259_sound⟩
def t25260 : Card gx false := ⟨Group315.side25260,Group315.side25260_sound⟩
def t25261 : Card gy true := ⟨Group315.side25261,Group315.side25261_sound⟩
def t25262 : Card gy true := ⟨Group315.side25262,Group315.side25262_sound⟩
def t25263 : Card gx false := ⟨Group315.side25263,Group315.side25263_sound⟩
def t25264 : Card gx false := ⟨Group315.side25264,Group315.side25264_sound⟩
def t25265 : Card gx false := ⟨Group315.side25265,Group315.side25265_sound⟩
def t25266 : Card gx false := ⟨Group315.side25266,Group315.side25266_sound⟩
def t25267 : Card gx false := ⟨Group316.side25267,Group316.side25267_sound⟩
def t25268 : Card gx false := ⟨Group316.side25268,Group316.side25268_sound⟩
def t25269 : Card gx false := ⟨Group316.side25269,Group316.side25269_sound⟩
def t25270 : Card gx false := ⟨Group316.side25270,Group316.side25270_sound⟩
def t25271 : Card gx false := ⟨Group316.side25271,Group316.side25271_sound⟩
def t25272 : Card gx false := ⟨Group316.side25272,Group316.side25272_sound⟩
def t25273 : Card gx false := ⟨Group316.side25273,Group316.side25273_sound⟩
def t25274 : Card gx false := ⟨Group316.side25274,Group316.side25274_sound⟩
def t25275 : Card gx false := ⟨Group316.side25275,Group316.side25275_sound⟩
def t25276 : Card gx false := ⟨Group316.side25276,Group316.side25276_sound⟩
def t25277 : Card gx false := ⟨Group316.side25277,Group316.side25277_sound⟩
def t25278 : Card gx false := ⟨Group316.side25278,Group316.side25278_sound⟩
def t25279 : Card gx false := ⟨Group316.side25279,Group316.side25279_sound⟩
def t25280 : Card gx false := ⟨Group316.side25280,Group316.side25280_sound⟩
def t25281 : Card gx false := ⟨Group316.side25281,Group316.side25281_sound⟩
def t25282 : Card gx false := ⟨Group316.side25282,Group316.side25282_sound⟩
def t25283 : Card gx false := ⟨Group316.side25283,Group316.side25283_sound⟩
def t25284 : Card gx false := ⟨Group316.side25284,Group316.side25284_sound⟩
def t25285 : Card gy true := ⟨Group316.side25285,Group316.side25285_sound⟩
def t25286 : Card gx false := ⟨Group316.side25286,Group316.side25286_sound⟩
def t25287 : Card gy true := ⟨Group316.side25287,Group316.side25287_sound⟩
def t25288 : Card gx false := ⟨Group316.side25288,Group316.side25288_sound⟩
def t25289 : Card gx false := ⟨Group316.side25289,Group316.side25289_sound⟩
def t25290 : Card gx false := ⟨Group316.side25290,Group316.side25290_sound⟩
def t25291 : Card gx false := ⟨Group316.side25291,Group316.side25291_sound⟩
def t25292 : Card gx false := ⟨Group316.side25292,Group316.side25292_sound⟩
def t25293 : Card gx false := ⟨Group316.side25293,Group316.side25293_sound⟩
def t25294 : Card gx false := ⟨Group316.side25294,Group316.side25294_sound⟩
def t25295 : Card gx false := ⟨Group316.side25295,Group316.side25295_sound⟩
def t25296 : Card gx false := ⟨Group316.side25296,Group316.side25296_sound⟩
def t25297 : Card gx false := ⟨Group316.side25297,Group316.side25297_sound⟩
def t25298 : Card gx false := ⟨Group316.side25298,Group316.side25298_sound⟩
def t25299 : Card gx false := ⟨Group316.side25299,Group316.side25299_sound⟩
def t25300 : Card gx false := ⟨Group316.side25300,Group316.side25300_sound⟩
def t25301 : Card gx false := ⟨Group316.side25301,Group316.side25301_sound⟩
def t25302 : Card gx false := ⟨Group316.side25302,Group316.side25302_sound⟩
def t25303 : Card gx false := ⟨Group316.side25303,Group316.side25303_sound⟩
def t25304 : Card gx false := ⟨Group316.side25304,Group316.side25304_sound⟩
def t25305 : Card gy true := ⟨Group316.side25305,Group316.side25305_sound⟩
def t25306 : Card gy true := ⟨Group316.side25306,Group316.side25306_sound⟩
def t25307 : Card gy true := ⟨Group316.side25307,Group316.side25307_sound⟩
def t25308 : Card gy true := ⟨Group316.side25308,Group316.side25308_sound⟩
def t25309 : Card gx false := ⟨Group316.side25309,Group316.side25309_sound⟩
def t25310 : Card gx false := ⟨Group316.side25310,Group316.side25310_sound⟩
def t25311 : Card gy true := ⟨Group316.side25311,Group316.side25311_sound⟩
def t25312 : Card gy true := ⟨Group316.side25312,Group316.side25312_sound⟩
def t25313 : Card gy true := ⟨Group316.side25313,Group316.side25313_sound⟩
def t25314 : Card gy true := ⟨Group316.side25314,Group316.side25314_sound⟩
def t25315 : Card gx false := ⟨Group316.side25315,Group316.side25315_sound⟩
def t25316 : Card gx false := ⟨Group316.side25316,Group316.side25316_sound⟩
def t25317 : Card gy true := ⟨Group316.side25317,Group316.side25317_sound⟩
def t25318 : Card gy true := ⟨Group316.side25318,Group316.side25318_sound⟩
def t25319 : Card gx false := ⟨Group316.side25319,Group316.side25319_sound⟩
def t25320 : Card gx false := ⟨Group316.side25320,Group316.side25320_sound⟩
def t25321 : Card gx false := ⟨Group316.side25321,Group316.side25321_sound⟩
def t25322 : Card gx false := ⟨Group316.side25322,Group316.side25322_sound⟩
def t25323 : Card gy true := ⟨Group316.side25323,Group316.side25323_sound⟩
def t25324 : Card gy true := ⟨Group316.side25324,Group316.side25324_sound⟩
def t25325 : Card gx false := ⟨Group316.side25325,Group316.side25325_sound⟩
def t25326 : Card gx false := ⟨Group316.side25326,Group316.side25326_sound⟩
def t25327 : Card gy true := ⟨Group316.side25327,Group316.side25327_sound⟩
def t25328 : Card gy true := ⟨Group316.side25328,Group316.side25328_sound⟩
def t25329 : Card gy true := ⟨Group316.side25329,Group316.side25329_sound⟩
def t25330 : Card gy true := ⟨Group316.side25330,Group316.side25330_sound⟩
def t25331 : Card gy true := ⟨Group316.side25331,Group316.side25331_sound⟩
def t25332 : Card gx false := ⟨Group316.side25332,Group316.side25332_sound⟩
def t25333 : Card gx false := ⟨Group316.side25333,Group316.side25333_sound⟩
def t25334 : Card gy true := ⟨Group316.side25334,Group316.side25334_sound⟩
def t25335 : Card gy true := ⟨Group316.side25335,Group316.side25335_sound⟩
def t25336 : Card gy true := ⟨Group316.side25336,Group316.side25336_sound⟩
def t25337 : Card gx false := ⟨Group316.side25337,Group316.side25337_sound⟩
def t25338 : Card gx false := ⟨Group316.side25338,Group316.side25338_sound⟩
def t25339 : Card gx false := ⟨Group316.side25339,Group316.side25339_sound⟩
def t25340 : Card gx false := ⟨Group316.side25340,Group316.side25340_sound⟩
def t25341 : Card gx false := ⟨Group316.side25341,Group316.side25341_sound⟩
def t25342 : Card gx false := ⟨Group316.side25342,Group316.side25342_sound⟩
def t25343 : Card gx false := ⟨Group316.side25343,Group316.side25343_sound⟩
def t25344 : Card gx false := ⟨Group316.side25344,Group316.side25344_sound⟩
def t25345 : Card gx false := ⟨Group316.side25345,Group316.side25345_sound⟩
def t25346 : Card gx false := ⟨Group316.side25346,Group316.side25346_sound⟩
def t25347 : Card gx false := ⟨Group316.side25347,Group316.side25347_sound⟩
def t25348 : Card gx false := ⟨Group316.side25348,Group316.side25348_sound⟩
def t25349 : Card gx false := ⟨Group316.side25349,Group316.side25349_sound⟩
def t25350 : Card gx false := ⟨Group316.side25350,Group316.side25350_sound⟩
def t25351 : Card gx false := ⟨Group316.side25351,Group316.side25351_sound⟩
def t25352 : Card gx false := ⟨Group316.side25352,Group316.side25352_sound⟩
def t25353 : Card gx false := ⟨Group316.side25353,Group316.side25353_sound⟩
def t25354 : Card gx false := ⟨Group316.side25354,Group316.side25354_sound⟩
def t25355 : Card gx false := ⟨Group316.side25355,Group316.side25355_sound⟩
def t25356 : Card gy true := ⟨Group316.side25356,Group316.side25356_sound⟩
def t25357 : Card gy true := ⟨Group316.side25357,Group316.side25357_sound⟩
def t25358 : Card gx false := ⟨Group316.side25358,Group316.side25358_sound⟩
def t25359 : Card gx false := ⟨Group316.side25359,Group316.side25359_sound⟩
def t25360 : Card gx false := ⟨Group316.side25360,Group316.side25360_sound⟩
def t25361 : Card gx false := ⟨Group316.side25361,Group316.side25361_sound⟩
def t25362 : Card gx false := ⟨Group316.side25362,Group316.side25362_sound⟩
def t25363 : Card gx false := ⟨Group316.side25363,Group316.side25363_sound⟩
def t25364 : Card gx false := ⟨Group316.side25364,Group316.side25364_sound⟩
def t25365 : Card gx false := ⟨Group316.side25365,Group316.side25365_sound⟩
def t25366 : Card gx false := ⟨Group316.side25366,Group316.side25366_sound⟩
def t25367 : Card gx false := ⟨Group317.side25367,Group317.side25367_sound⟩
def t25368 : Card gx false := ⟨Group317.side25368,Group317.side25368_sound⟩
def t25369 : Card gx false := ⟨Group317.side25369,Group317.side25369_sound⟩
def t25370 : Card gx false := ⟨Group317.side25370,Group317.side25370_sound⟩
def t25371 : Card gx false := ⟨Group317.side25371,Group317.side25371_sound⟩
def t25372 : Card gx false := ⟨Group317.side25372,Group317.side25372_sound⟩
def t25373 : Card gx false := ⟨Group317.side25373,Group317.side25373_sound⟩
def t25374 : Card gx false := ⟨Group317.side25374,Group317.side25374_sound⟩
def t25375 : Card gy true := ⟨Group317.side25375,Group317.side25375_sound⟩
def t25376 : Card gy true := ⟨Group317.side25376,Group317.side25376_sound⟩
def t25377 : Card gx false := ⟨Group317.side25377,Group317.side25377_sound⟩
def t25378 : Card gy true := ⟨Group317.side25378,Group317.side25378_sound⟩
def t25379 : Card gy true := ⟨Group317.side25379,Group317.side25379_sound⟩
def t25380 : Card gy true := ⟨Group317.side25380,Group317.side25380_sound⟩
def t25381 : Card gy true := ⟨Group317.side25381,Group317.side25381_sound⟩
def t25382 : Card gx false := ⟨Group317.side25382,Group317.side25382_sound⟩
def t25383 : Card gx false := ⟨Group317.side25383,Group317.side25383_sound⟩
def t25384 : Card gx false := ⟨Group317.side25384,Group317.side25384_sound⟩
def t25385 : Card gx false := ⟨Group317.side25385,Group317.side25385_sound⟩
def t25386 : Card gx false := ⟨Group317.side25386,Group317.side25386_sound⟩
def t25387 : Card gx false := ⟨Group317.side25387,Group317.side25387_sound⟩
def t25388 : Card gx false := ⟨Group317.side25388,Group317.side25388_sound⟩
def t25389 : Card gx false := ⟨Group317.side25389,Group317.side25389_sound⟩
def t25390 : Card gx false := ⟨Group317.side25390,Group317.side25390_sound⟩
def t25391 : Card gx false := ⟨Group317.side25391,Group317.side25391_sound⟩
def t25392 : Card gx false := ⟨Group317.side25392,Group317.side25392_sound⟩
def t25393 : Card gx false := ⟨Group317.side25393,Group317.side25393_sound⟩
def t25394 : Card gx false := ⟨Group317.side25394,Group317.side25394_sound⟩
def t25395 : Card gy true := ⟨Group317.side25395,Group317.side25395_sound⟩
def t25396 : Card gy true := ⟨Group317.side25396,Group317.side25396_sound⟩
def t25397 : Card gy true := ⟨Group317.side25397,Group317.side25397_sound⟩
def t25398 : Card gy true := ⟨Group317.side25398,Group317.side25398_sound⟩
def t25399 : Card gx false := ⟨Group317.side25399,Group317.side25399_sound⟩
def t25400 : Card gy true := ⟨Group317.side25400,Group317.side25400_sound⟩
def t25401 : Card gy true := ⟨Group317.side25401,Group317.side25401_sound⟩
def t25402 : Card gx false := ⟨Group317.side25402,Group317.side25402_sound⟩
def t25403 : Card gy true := ⟨Group317.side25403,Group317.side25403_sound⟩
def t25404 : Card gy true := ⟨Group317.side25404,Group317.side25404_sound⟩
def t25405 : Card gx false := ⟨Group317.side25405,Group317.side25405_sound⟩
def t25406 : Card gx false := ⟨Group317.side25406,Group317.side25406_sound⟩
def t25407 : Card gy true := ⟨Group317.side25407,Group317.side25407_sound⟩
def t25408 : Card gy true := ⟨Group317.side25408,Group317.side25408_sound⟩
def t25409 : Card gy true := ⟨Group317.side25409,Group317.side25409_sound⟩
def t25410 : Card gy true := ⟨Group317.side25410,Group317.side25410_sound⟩
def t25411 : Card gy true := ⟨Group317.side25411,Group317.side25411_sound⟩
def t25412 : Card gy true := ⟨Group317.side25412,Group317.side25412_sound⟩
def t25413 : Card gy true := ⟨Group317.side25413,Group317.side25413_sound⟩
def t25414 : Card gy true := ⟨Group317.side25414,Group317.side25414_sound⟩
def t25415 : Card gy true := ⟨Group317.side25415,Group317.side25415_sound⟩
def t25416 : Card gy true := ⟨Group317.side25416,Group317.side25416_sound⟩
def t25417 : Card gx false := ⟨Group317.side25417,Group317.side25417_sound⟩
def t25418 : Card gx false := ⟨Group317.side25418,Group317.side25418_sound⟩
def t25419 : Card gx false := ⟨Group317.side25419,Group317.side25419_sound⟩
def t25420 : Card gx false := ⟨Group317.side25420,Group317.side25420_sound⟩
def t25421 : Card gy true := ⟨Group317.side25421,Group317.side25421_sound⟩
def t25422 : Card gy true := ⟨Group317.side25422,Group317.side25422_sound⟩
def t25423 : Card gx false := ⟨Group317.side25423,Group317.side25423_sound⟩
def t25424 : Card gx false := ⟨Group317.side25424,Group317.side25424_sound⟩
def t25425 : Card gx false := ⟨Group317.side25425,Group317.side25425_sound⟩
def t25426 : Card gx false := ⟨Group317.side25426,Group317.side25426_sound⟩
def t25427 : Card gx false := ⟨Group317.side25427,Group317.side25427_sound⟩
def t25428 : Card gx false := ⟨Group317.side25428,Group317.side25428_sound⟩
def t25429 : Card gx false := ⟨Group317.side25429,Group317.side25429_sound⟩
def t25430 : Card gx false := ⟨Group317.side25430,Group317.side25430_sound⟩
def t25431 : Card gx false := ⟨Group317.side25431,Group317.side25431_sound⟩
def t25432 : Card gx false := ⟨Group317.side25432,Group317.side25432_sound⟩
def t25433 : Card gx false := ⟨Group317.side25433,Group317.side25433_sound⟩
def t25434 : Card gx false := ⟨Group317.side25434,Group317.side25434_sound⟩
def t25435 : Card gy true := ⟨Group317.side25435,Group317.side25435_sound⟩
def t25436 : Card gx false := ⟨Group317.side25436,Group317.side25436_sound⟩
def t25437 : Card gy true := ⟨Group317.side25437,Group317.side25437_sound⟩
def t25438 : Card gx false := ⟨Group317.side25438,Group317.side25438_sound⟩
def t25439 : Card gx false := ⟨Group317.side25439,Group317.side25439_sound⟩
def t25440 : Card gx false := ⟨Group317.side25440,Group317.side25440_sound⟩
def t25441 : Card gx false := ⟨Group317.side25441,Group317.side25441_sound⟩
def t25442 : Card gy true := ⟨Group317.side25442,Group317.side25442_sound⟩
def t25443 : Card gx false := ⟨Group317.side25443,Group317.side25443_sound⟩
def t25444 : Card gy true := ⟨Group317.side25444,Group317.side25444_sound⟩
def t25445 : Card gy true := ⟨Group317.side25445,Group317.side25445_sound⟩
def t25446 : Card gy true := ⟨Group317.side25446,Group317.side25446_sound⟩
def t25447 : Card gy true := ⟨Group317.side25447,Group317.side25447_sound⟩
def t25448 : Card gy true := ⟨Group317.side25448,Group317.side25448_sound⟩
def t25449 : Card gx false := ⟨Group317.side25449,Group317.side25449_sound⟩
def t25450 : Card gx false := ⟨Group317.side25450,Group317.side25450_sound⟩
def t25451 : Card gx false := ⟨Group317.side25451,Group317.side25451_sound⟩
def t25452 : Card gx false := ⟨Group317.side25452,Group317.side25452_sound⟩
def t25453 : Card gx false := ⟨Group317.side25453,Group317.side25453_sound⟩
def t25454 : Card gx false := ⟨Group318.side25454,Group318.side25454_sound⟩
def t25455 : Card gx false := ⟨Group318.side25455,Group318.side25455_sound⟩
def t25456 : Card gx false := ⟨Group318.side25456,Group318.side25456_sound⟩
def t25457 : Card gx false := ⟨Group318.side25457,Group318.side25457_sound⟩
def t25458 : Card gx false := ⟨Group318.side25458,Group318.side25458_sound⟩
def t25459 : Card gx false := ⟨Group318.side25459,Group318.side25459_sound⟩
def t25460 : Card gy true := ⟨Group318.side25460,Group318.side25460_sound⟩
def t25461 : Card gy true := ⟨Group318.side25461,Group318.side25461_sound⟩
def t25462 : Card gx false := ⟨Group318.side25462,Group318.side25462_sound⟩
def t25463 : Card gy true := ⟨Group318.side25463,Group318.side25463_sound⟩
def t25464 : Card gy true := ⟨Group318.side25464,Group318.side25464_sound⟩
def t25465 : Card gy true := ⟨Group318.side25465,Group318.side25465_sound⟩
def t25466 : Card gy true := ⟨Group318.side25466,Group318.side25466_sound⟩
def t25467 : Card gy true := ⟨Group318.side25467,Group318.side25467_sound⟩
def t25468 : Card gy true := ⟨Group318.side25468,Group318.side25468_sound⟩
def t25469 : Card gx false := ⟨Group318.side25469,Group318.side25469_sound⟩
def t25470 : Card gx false := ⟨Group318.side25470,Group318.side25470_sound⟩
def t25471 : Card gx false := ⟨Group318.side25471,Group318.side25471_sound⟩
def t25472 : Card gx false := ⟨Group318.side25472,Group318.side25472_sound⟩
def t25473 : Card gx false := ⟨Group318.side25473,Group318.side25473_sound⟩
def t25474 : Card gx false := ⟨Group318.side25474,Group318.side25474_sound⟩
def t25475 : Card gx false := ⟨Group318.side25475,Group318.side25475_sound⟩
def t25476 : Card gx false := ⟨Group318.side25476,Group318.side25476_sound⟩
def t25477 : Card gx false := ⟨Group318.side25477,Group318.side25477_sound⟩
def t25478 : Card gx false := ⟨Group318.side25478,Group318.side25478_sound⟩
def t25479 : Card gx false := ⟨Group318.side25479,Group318.side25479_sound⟩
def t25480 : Card gx false := ⟨Group318.side25480,Group318.side25480_sound⟩
def t25481 : Card gx false := ⟨Group318.side25481,Group318.side25481_sound⟩
def t25482 : Card gx false := ⟨Group318.side25482,Group318.side25482_sound⟩
def t25483 : Card gx false := ⟨Group318.side25483,Group318.side25483_sound⟩
def t25484 : Card gx false := ⟨Group318.side25484,Group318.side25484_sound⟩
def t25485 : Card gx false := ⟨Group318.side25485,Group318.side25485_sound⟩
def t25486 : Card gx false := ⟨Group318.side25486,Group318.side25486_sound⟩
def t25487 : Card gx false := ⟨Group318.side25487,Group318.side25487_sound⟩
def t25488 : Card gx false := ⟨Group318.side25488,Group318.side25488_sound⟩
def t25489 : Card gy true := ⟨Group318.side25489,Group318.side25489_sound⟩
def t25490 : Card gy true := ⟨Group318.side25490,Group318.side25490_sound⟩
def t25491 : Card gy true := ⟨Group318.side25491,Group318.side25491_sound⟩
def t25492 : Card gy true := ⟨Group318.side25492,Group318.side25492_sound⟩
def t25493 : Card gx false := ⟨Group318.side25493,Group318.side25493_sound⟩
def t25494 : Card gy true := ⟨Group318.side25494,Group318.side25494_sound⟩
def t25495 : Card gy true := ⟨Group318.side25495,Group318.side25495_sound⟩
def t25496 : Card gx false := ⟨Group318.side25496,Group318.side25496_sound⟩
def t25497 : Card gy true := ⟨Group318.side25497,Group318.side25497_sound⟩
def t25498 : Card gy true := ⟨Group318.side25498,Group318.side25498_sound⟩
def t25499 : Card gy true := ⟨Group318.side25499,Group318.side25499_sound⟩
def t25500 : Card gy true := ⟨Group318.side25500,Group318.side25500_sound⟩
def t25501 : Card gy true := ⟨Group318.side25501,Group318.side25501_sound⟩
def t25502 : Card gy true := ⟨Group318.side25502,Group318.side25502_sound⟩
def t25503 : Card gx false := ⟨Group318.side25503,Group318.side25503_sound⟩
def t25504 : Card gx false := ⟨Group318.side25504,Group318.side25504_sound⟩
def t25505 : Card gx false := ⟨Group318.side25505,Group318.side25505_sound⟩
def t25506 : Card gx false := ⟨Group318.side25506,Group318.side25506_sound⟩
def t25507 : Card gx false := ⟨Group318.side25507,Group318.side25507_sound⟩
def t25508 : Card gx false := ⟨Group318.side25508,Group318.side25508_sound⟩
def t25509 : Card gx false := ⟨Group318.side25509,Group318.side25509_sound⟩
def t25510 : Card gx false := ⟨Group318.side25510,Group318.side25510_sound⟩
def t25511 : Card gx false := ⟨Group318.side25511,Group318.side25511_sound⟩
def t25512 : Card gx false := ⟨Group318.side25512,Group318.side25512_sound⟩
def t25513 : Card gy true := ⟨Group318.side25513,Group318.side25513_sound⟩
def t25514 : Card gy true := ⟨Group318.side25514,Group318.side25514_sound⟩
def t25515 : Card gx false := ⟨Group318.side25515,Group318.side25515_sound⟩
def t25516 : Card gx false := ⟨Group318.side25516,Group318.side25516_sound⟩
def t25517 : Card gy true := ⟨Group318.side25517,Group318.side25517_sound⟩
def t25518 : Card gy true := ⟨Group318.side25518,Group318.side25518_sound⟩
def t25519 : Card gy true := ⟨Group318.side25519,Group318.side25519_sound⟩
def t25520 : Card gy true := ⟨Group318.side25520,Group318.side25520_sound⟩
def t25521 : Card gy true := ⟨Group318.side25521,Group318.side25521_sound⟩
def t25522 : Card gy true := ⟨Group318.side25522,Group318.side25522_sound⟩
def t25523 : Card gy true := ⟨Group318.side25523,Group318.side25523_sound⟩
def t25524 : Card gy true := ⟨Group318.side25524,Group318.side25524_sound⟩
def t25525 : Card gx false := ⟨Group318.side25525,Group318.side25525_sound⟩
def t25526 : Card gy true := ⟨Group318.side25526,Group318.side25526_sound⟩
def t25527 : Card gy true := ⟨Group318.side25527,Group318.side25527_sound⟩
def t25528 : Card gy true := ⟨Group318.side25528,Group318.side25528_sound⟩
def t25529 : Card gy true := ⟨Group318.side25529,Group318.side25529_sound⟩
def t25530 : Card gy true := ⟨Group318.side25530,Group318.side25530_sound⟩
def t25531 : Card gy true := ⟨Group318.side25531,Group318.side25531_sound⟩
def t25532 : Card gy true := ⟨Group318.side25532,Group318.side25532_sound⟩
def t25533 : Card gy true := ⟨Group318.side25533,Group318.side25533_sound⟩
def t25534 : Card gy true := ⟨Group318.side25534,Group318.side25534_sound⟩
def t25535 : Card gy true := ⟨Group318.side25535,Group318.side25535_sound⟩
def t25536 : Card gy true := ⟨Group318.side25536,Group318.side25536_sound⟩
def t25537 : Card gy true := ⟨Group318.side25537,Group318.side25537_sound⟩
def t25538 : Card gy true := ⟨Group318.side25538,Group318.side25538_sound⟩
def t25539 : Card gy true := ⟨Group318.side25539,Group318.side25539_sound⟩
def t25540 : Card gx false := ⟨Group318.side25540,Group318.side25540_sound⟩
def t25541 : Card gx false := ⟨Group318.side25541,Group318.side25541_sound⟩
def t25542 : Card gy true := ⟨Group318.side25542,Group318.side25542_sound⟩
def t25543 : Card gy true := ⟨Group318.side25543,Group318.side25543_sound⟩
def t25544 : Card gy true := ⟨Group318.side25544,Group318.side25544_sound⟩
def t25545 : Card gy true := ⟨Group318.side25545,Group318.side25545_sound⟩
def t25546 : Card gy true := ⟨Group318.side25546,Group318.side25546_sound⟩
def t25547 : Card gy true := ⟨Group319.side25547,Group319.side25547_sound⟩
def t25548 : Card gx false := ⟨Group319.side25548,Group319.side25548_sound⟩
def t25549 : Card gx false := ⟨Group319.side25549,Group319.side25549_sound⟩
def t25550 : Card gx false := ⟨Group319.side25550,Group319.side25550_sound⟩
def t25551 : Card gx false := ⟨Group319.side25551,Group319.side25551_sound⟩
def t25552 : Card gx false := ⟨Group319.side25552,Group319.side25552_sound⟩
def t25553 : Card gx false := ⟨Group319.side25553,Group319.side25553_sound⟩
def t25554 : Card gx false := ⟨Group319.side25554,Group319.side25554_sound⟩
def t25555 : Card gx false := ⟨Group319.side25555,Group319.side25555_sound⟩
def t25556 : Card gx false := ⟨Group319.side25556,Group319.side25556_sound⟩
def t25557 : Card gx false := ⟨Group319.side25557,Group319.side25557_sound⟩
def t25558 : Card gx false := ⟨Group319.side25558,Group319.side25558_sound⟩
def t25559 : Card gx false := ⟨Group319.side25559,Group319.side25559_sound⟩
def t25560 : Card gx false := ⟨Group319.side25560,Group319.side25560_sound⟩
def t25561 : Card gx false := ⟨Group319.side25561,Group319.side25561_sound⟩
def t25562 : Card gx false := ⟨Group319.side25562,Group319.side25562_sound⟩
def t25563 : Card gx false := ⟨Group319.side25563,Group319.side25563_sound⟩
def t25564 : Card gx false := ⟨Group319.side25564,Group319.side25564_sound⟩
def t25565 : Card gx false := ⟨Group319.side25565,Group319.side25565_sound⟩
def t25566 : Card gx false := ⟨Group319.side25566,Group319.side25566_sound⟩
def t25567 : Card gx false := ⟨Group319.side25567,Group319.side25567_sound⟩
def t25568 : Card gx false := ⟨Group319.side25568,Group319.side25568_sound⟩
def t25569 : Card gx false := ⟨Group319.side25569,Group319.side25569_sound⟩
def t25570 : Card gx false := ⟨Group319.side25570,Group319.side25570_sound⟩
def t25571 : Card gx false := ⟨Group319.side25571,Group319.side25571_sound⟩
def t25572 : Card gx false := ⟨Group319.side25572,Group319.side25572_sound⟩
def t25573 : Card gy true := ⟨Group319.side25573,Group319.side25573_sound⟩
def t25574 : Card gy true := ⟨Group319.side25574,Group319.side25574_sound⟩
def t25575 : Card gy true := ⟨Group319.side25575,Group319.side25575_sound⟩
def t25576 : Card gy true := ⟨Group319.side25576,Group319.side25576_sound⟩
def t25577 : Card gy true := ⟨Group319.side25577,Group319.side25577_sound⟩
def t25578 : Card gx false := ⟨Group319.side25578,Group319.side25578_sound⟩
def t25579 : Card gx false := ⟨Group319.side25579,Group319.side25579_sound⟩
def t25580 : Card gx false := ⟨Group319.side25580,Group319.side25580_sound⟩
def t25581 : Card gx false := ⟨Group319.side25581,Group319.side25581_sound⟩
def t25582 : Card gx false := ⟨Group319.side25582,Group319.side25582_sound⟩
def t25583 : Card gy true := ⟨Group319.side25583,Group319.side25583_sound⟩
def t25584 : Card gx false := ⟨Group319.side25584,Group319.side25584_sound⟩
def t25585 : Card gy true := ⟨Group319.side25585,Group319.side25585_sound⟩
def t25586 : Card gx false := ⟨Group319.side25586,Group319.side25586_sound⟩
def t25587 : Card gx false := ⟨Group319.side25587,Group319.side25587_sound⟩
def t25588 : Card gx false := ⟨Group319.side25588,Group319.side25588_sound⟩
def t25589 : Card gx false := ⟨Group319.side25589,Group319.side25589_sound⟩
def t25590 : Card gx false := ⟨Group319.side25590,Group319.side25590_sound⟩
def t25591 : Card gx false := ⟨Group319.side25591,Group319.side25591_sound⟩
def t25592 : Card gx false := ⟨Group319.side25592,Group319.side25592_sound⟩
def t25593 : Card gx false := ⟨Group319.side25593,Group319.side25593_sound⟩
def t25594 : Card gx false := ⟨Group319.side25594,Group319.side25594_sound⟩
def t25595 : Card gx false := ⟨Group319.side25595,Group319.side25595_sound⟩
def t25596 : Card gx false := ⟨Group319.side25596,Group319.side25596_sound⟩
def t25597 : Card gx false := ⟨Group319.side25597,Group319.side25597_sound⟩
def t25598 : Card gx false := ⟨Group319.side25598,Group319.side25598_sound⟩
def t25599 : Card gy true := ⟨Group319.side25599,Group319.side25599_sound⟩
def t25600 : Card gy true := ⟨Group319.side25600,Group319.side25600_sound⟩
def t25601 : Card gy true := ⟨Group319.side25601,Group319.side25601_sound⟩
def t25602 : Card gy true := ⟨Group319.side25602,Group319.side25602_sound⟩
def t25603 : Card gy true := ⟨Group319.side25603,Group319.side25603_sound⟩
def t25604 : Card gy true := ⟨Group319.side25604,Group319.side25604_sound⟩
def t25605 : Card gy true := ⟨Group319.side25605,Group319.side25605_sound⟩
def t25606 : Card gy true := ⟨Group319.side25606,Group319.side25606_sound⟩
def t25607 : Card gx false := ⟨Group319.side25607,Group319.side25607_sound⟩
def t25608 : Card gx false := ⟨Group319.side25608,Group319.side25608_sound⟩
def t25609 : Card gy true := ⟨Group319.side25609,Group319.side25609_sound⟩
def t25610 : Card gy true := ⟨Group319.side25610,Group319.side25610_sound⟩
def t25611 : Card gy true := ⟨Group319.side25611,Group319.side25611_sound⟩
def t25612 : Card gy true := ⟨Group319.side25612,Group319.side25612_sound⟩
def t25613 : Card gy true := ⟨Group319.side25613,Group319.side25613_sound⟩
def t25614 : Card gy true := ⟨Group319.side25614,Group319.side25614_sound⟩
def t25615 : Card gy true := ⟨Group319.side25615,Group319.side25615_sound⟩
def t25616 : Card gy true := ⟨Group319.side25616,Group319.side25616_sound⟩
def t25617 : Card gy true := ⟨Group319.side25617,Group319.side25617_sound⟩
def t25618 : Card gy true := ⟨Group319.side25618,Group319.side25618_sound⟩
def t25619 : Card gy true := ⟨Group319.side25619,Group319.side25619_sound⟩
def t25620 : Card gy true := ⟨Group319.side25620,Group319.side25620_sound⟩
def t25621 : Card gy true := ⟨Group319.side25621,Group319.side25621_sound⟩
def t25622 : Card gy true := ⟨Group319.side25622,Group319.side25622_sound⟩
def t25623 : Card gy true := ⟨Group319.side25623,Group319.side25623_sound⟩
def t25624 : Card gy true := ⟨Group319.side25624,Group319.side25624_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 377500000000000000000000000
(.left false 250000000000000000000000000
(.right false 188750000000000000000000000
(.stop 63 t25128 t25129)
(.left false 125000000000000000000000000
(.stop 63 t25130 t25131)
(.right false 283125000000000000000000000
(.stop 63 t25132 t25133)
(.stop 63 t25132 t25134))))
(.right false 188750000000000000000000000
(.left false 375000000000000000000000000
(.stop 63 t25135 t25129)
(.stop 95 t25136 t25129))
(.left false 375000000000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t25135 t25133)
(.stop 95 t25135 t25134))
(.right false 283125000000000000000000000
(.stop 95 t25136 t25133)
(.right true 176250000000000000000000000
(.stop 95 t25136 t25138)
(.stop 95 t25136 t25137))))))
(.left false 250000000000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.stop 95 t25130 t25139)
(.right true 176250000000000000000000000
(.stop 63 t25132 t25141)
(.stop 95 t25132 t25140)))
(.left false 125000000000000000000000000
(.stop 95 t25130 t25142)
(.right true 176250000000000000000000000
(.stop 63 t25132 t25144)
(.stop 95 t25132 t25143))))
(.right false 566250000000000000000000000
(.left false 375000000000000000000000000
(.right true 176250000000000000000000000
(.stop 127 t25135 t25141)
(.right false 471875000000000000000000000
(.stop 95 t25135 t25145)
(.stop 95 t25135 t25146)))
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t25136 t25150)
(.stop 127 t25136 t25149))
(.left true 176250000000000000000000000
(.stop 95 t25148 t25140)
(.right false 471875000000000000000000000
(.stop 95 t25147 t25145)
(.stop 95 t25147 t25146)))))
(.left false 375000000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t25135 t25144)
(.left true 176250000000000000000000000
(.stop 95 t25152 t25143)
(.stop 95 t25151 t25143)))
(.right true 176250000000000000000000000
(.left true 176250000000000000000000000
(.stop 63 t25148 t25144)
(.stop 95 t25147 t25144))
(.left true 176250000000000000000000000
(.stop 95 t25148 t25143)
(.right false 660625000000000000000000000
(.stop 95 t25147 t25153)
(.stop 95 t25147 t25154))))))))
(.right false 377500000000000000000000000
(.left false 750000000000000000000000000
(.right false 188750000000000000000000000
(.left false 625000000000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t25155 t25156)
(.stop 95 t25155 t25157))
(.right false 94375000000000000000000000
(.stop 63 t25158 t25156)
(.stop 95 t25158 t25157)))
(.right false 283125000000000000000000000
(.left false 625000000000000000000000000
(.left true 176250000000000000000000000
(.stop 63 t25160 t25133)
(.stop 95 t25159 t25133))
(.left true 176250000000000000000000000
(.stop 63 t25162 t25133)
(.stop 95 t25161 t25133)))
(.left true 176250000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t25160 t25134)
(.stop 95 t25162 t25134))
(.left false 625000000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t25159 t25138)
(.stop 95 t25159 t25137))
(.right true 176250000000000000000000000
(.stop 95 t25161 t25138)
(.stop 95 t25161 t25137))))))
(.right false 188750000000000000000000000
(.left false 875000000000000000000000000
(.right false 94375000000000000000000000
(.stop 95 t25163 t25156)
(.left true 176250000000000000000000000
(.stop 63 t25165 t25157)
(.stop 95 t25164 t25157)))
(.right false 94375000000000000000000000
(.stop 95 t25166 t25156)
(.left true 176250000000000000000000000
(.stop 63 t25168 t25157)
(.stop 95 t25167 t25157))))
(.right false 283125000000000000000000000
(.left true 176250000000000000000000000
(.left false 875000000000000000000000000
(.stop 63 t25165 t25133)
(.stop 63 t25168 t25133))
(.left false 875000000000000000000000000
(.stop 95 t25164 t25133)
(.stop 159 t25167 t25133)))
(.left true 176250000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t25165 t25134)
(.stop 95 t25168 t25134))
(.right true 176250000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t25164 t25138)
(.stop 95 t25167 t25138))
(.left false 875000000000000000000000000
(.stop 95 t25164 t25137)
(.stop 95 t25167 t25137)))))))
(.left false 750000000000000000000000000
(.right false 566250000000000000000000000
(.right true 176250000000000000000000000
(.left true 176250000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t25160 t25141)
(.stop 95 t25162 t25141))
(.left false 625000000000000000000000000
(.stop 159 t25159 t25141)
(.right true 102812500000000000000000000
(.stop 95 t25161 t25150)
(.stop 95 t25161 t25149))))
(.left true 176250000000000000000000000
(.right false 471875000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t25160 t25145)
(.stop 95 t25162 t25145))
(.left false 625000000000000000000000000
(.stop 95 t25160 t25146)
(.stop 95 t25162 t25146)))
(.left false 625000000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t25159 t25145)
(.stop 95 t25159 t25146))
(.right false 471875000000000000000000000
(.stop 95 t25161 t25145)
(.stop 95 t25161 t25146)))))
(.right true 176250000000000000000000000
(.left true 176250000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t25160 t25144)
(.stop 95 t25162 t25144))
(.left false 625000000000000000000000000
(.stop 127 t25159 t25144)
(.right true 102812500000000000000000000
(.stop 95 t25161 t25176)
(.stop 95 t25161 t25175))))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t25174 t25143)
(.stop 159 t25173 t25143))
(.left false 625000000000000000000000000
(.right true 220312500000000000000000000
(.stop 95 t25159 t25170)
(.stop 127 t25159 t25169))
(.right true 220312500000000000000000000
(.stop 127 t25161 t25170)
(.left true 220312500000000000000000000
(.stop 95 t25172 t25169)
(.stop 127 t25171 t25169)))))))
(.right false 566250000000000000000000000
(.right true 176250000000000000000000000
(.left true 176250000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t25165 t25141)
(.stop 95 t25168 t25141))
(.right true 102812500000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t25164 t25150)
(.stop 95 t25167 t25150))
(.left false 875000000000000000000000000
(.stop 95 t25164 t25149)
(.stop 95 t25167 t25149))))
(.left true 176250000000000000000000000
(.right false 471875000000000000000000000
(.stop 159 t25177 t25145)
(.stop 159 t25177 t25146))
(.right false 471875000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t25164 t25145)
(.stop 95 t25167 t25145))
(.left false 875000000000000000000000000
(.stop 95 t25164 t25146)
(.stop 95 t25167 t25146)))))
(.right true 176250000000000000000000000
(.left true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t25177 t25176)
(.stop 95 t25177 t25175))
(.right true 102812500000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t25164 t25176)
(.stop 95 t25167 t25176))
(.left false 875000000000000000000000000
(.stop 95 t25164 t25175)
(.stop 95 t25167 t25175))))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t25183 t25143)
(.stop 127 t25182 t25143))
(.right true 220312500000000000000000000
(.left false 875000000000000000000000000
(.stop 127 t25164 t25170)
(.stop 127 t25167 t25170))
(.left false 875000000000000000000000000
(.left true 220312500000000000000000000
(.stop 95 t25179 t25169)
(.stop 127 t25178 t25169))
(.left true 220312500000000000000000000
(.stop 95 t25181 t25169)
(.stop 127 t25180 t25169))))))))))

theorem tree11_ok : Route.test 92 359 61130661128479 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 377500000000000000000000000
(.left false 250000000000000000000000000
(.right false 188750000000000000000000000
(.stop 95 t25128 t25184)
(.right false 283125000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t25130 t25185)
(.stop 63 t25132 t25185))
(.left false 125000000000000000000000000
(.stop 63 t25130 t25186)
(.stop 95 t25132 t25186))))
(.right false 188750000000000000000000000
(.left false 375000000000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t25135 t25187)
(.stop 63 t25135 t25188))
(.right false 94375000000000000000000000
(.stop 63 t25136 t25187)
(.left true 176250000000000000000000000
(.stop 63 t25148 t25188)
(.stop 95 t25147 t25188))))
(.left false 375000000000000000000000000
(.right false 283125000000000000000000000
(.left true 176250000000000000000000000
(.stop 63 t25152 t25185)
(.stop 95 t25151 t25185))
(.left true 176250000000000000000000000
(.stop 95 t25152 t25186)
(.stop 127 t25151 t25186)))
(.right false 283125000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t25148 t25185)
(.right false 235937500000000000000000000
(.stop 95 t25147 t25189)
(.stop 95 t25147 t25190)))
(.left true 176250000000000000000000000
(.stop 95 t25148 t25186)
(.right false 330312500000000000000000000
(.stop 95 t25147 t25191)
(.stop 127 t25147 t25192)))))))
(.right false 566250000000000000000000000
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t25130 t25193)
(.stop 95 t25130 t25194))
(.right false 471875000000000000000000000
(.stop 127 t25132 t25193)
(.left false 187500000000000000000000000
(.stop 95 t25195 t25194)
(.stop 95 t25196 t25194))))
(.left false 375000000000000000000000000
(.right false 471875000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t25152 t25193)
(.stop 191 t25151 t25193))
(.left true 176250000000000000000000000
(.stop 95 t25152 t25194)
(.left false 312500000000000000000000000
(.stop 95 t25197 t25194)
(.stop 95 t25198 t25194))))
(.right false 471875000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t25148 t25193)
(.left false 437500000000000000000000000
(.stop 95 t25199 t25193)
(.stop 127 t25200 t25193)))
(.left true 176250000000000000000000000
(.stop 127 t25148 t25194)
(.left false 437500000000000000000000000
(.stop 127 t25199 t25194)
(.stop 127 t25200 t25194))))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t25130 t25201)
(.stop 95 t25130 t25202))
(.right false 660625000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t25195 t25201)
(.stop 95 t25196 t25201))
(.left false 187500000000000000000000000
(.stop 95 t25195 t25202)
(.stop 95 t25196 t25202))))
(.left false 375000000000000000000000000
(.left true 176250000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t25152 t25201)
(.stop 127 t25152 t25202))
(.left false 312500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t25197 t25201)
(.stop 95 t25197 t25202))
(.right false 660625000000000000000000000
(.stop 95 t25198 t25201)
(.stop 95 t25198 t25202))))
(.left true 176250000000000000000000000
(.right false 660625000000000000000000000
(.stop 159 t25148 t25201)
(.stop 127 t25148 t25202))
(.right false 660625000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t25199 t25201)
(.stop 127 t25200 t25201))
(.stop 191 t25147 t25202)))))))
(.right false 377500000000000000000000000
(.left false 750000000000000000000000000
(.right false 188750000000000000000000000
(.left false 625000000000000000000000000
(.right false 94375000000000000000000000
(.stop 95 t25155 t25187)
(.left true 176250000000000000000000000
(.stop 63 t25160 t25188)
(.stop 95 t25159 t25188)))
(.right false 94375000000000000000000000
(.left true 176250000000000000000000000
(.stop 63 t25162 t25187)
(.stop 95 t25161 t25187))
(.left true 176250000000000000000000000
(.stop 63 t25162 t25188)
(.right false 141562500000000000000000000
(.stop 95 t25161 t25203)
(.stop 95 t25161 t25204)))))
(.right false 283125000000000000000000000
(.left false 625000000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t25160 t25185)
(.right false 235937500000000000000000000
(.stop 95 t25159 t25189)
(.stop 95 t25159 t25190)))
(.left true 176250000000000000000000000
(.stop 95 t25162 t25185)
(.right false 235937500000000000000000000
(.stop 95 t25161 t25189)
(.stop 127 t25161 t25190))))
(.left true 176250000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t25160 t25186)
(.stop 127 t25162 t25186))
(.left false 625000000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t25159 t25191)
(.stop 127 t25159 t25192))
(.right false 330312500000000000000000000
(.stop 159 t25161 t25191)
(.stop 159 t25161 t25192))))))
(.right false 188750000000000000000000000
(.right false 94375000000000000000000000
(.left false 875000000000000000000000000
(.left true 176250000000000000000000000
(.stop 63 t25165 t25187)
(.stop 95 t25164 t25187))
(.left true 176250000000000000000000000
(.stop 63 t25168 t25187)
(.stop 95 t25167 t25187)))
(.left false 875000000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t25165 t25188)
(.right false 141562500000000000000000000
(.stop 95 t25164 t25203)
(.stop 95 t25164 t25204)))
(.left true 176250000000000000000000000
(.stop 95 t25168 t25188)
(.right false 141562500000000000000000000
(.stop 95 t25167 t25203)
(.stop 95 t25167 t25204)))))
(.right false 283125000000000000000000000
(.left true 176250000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t25165 t25185)
(.left true 102812500000000000000000000
(.stop 63 t25206 t25185)
(.stop 95 t25205 t25185)))
(.left false 875000000000000000000000000
(.right false 235937500000000000000000000
(.stop 127 t25164 t25189)
(.stop 127 t25164 t25190))
(.right false 235937500000000000000000000
(.stop 127 t25167 t25189)
(.stop 255 t25167 t25190))))
(.left true 176250000000000000000000000
(.left false 875000000000000000000000000
(.left true 102812500000000000000000000
(.stop 63 t25208 t25186)
(.stop 95 t25207 t25186))
(.left true 102812500000000000000000000
(.stop 63 t25206 t25186)
(.stop 95 t25205 t25186)))
(.left false 875000000000000000000000000
(.right false 330312500000000000000000000
(.left true 220312500000000000000000000
(.stop 95 t25179 t25191)
(.stop 127 t25178 t25191))
(.left true 220312500000000000000000000
(.stop 127 t25179 t25192)
(.stop 127 t25178 t25192)))
(.right false 330312500000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t25181 t25191)
(.stop 127 t25180 t25191))
(.left true 220312500000000000000000000
(.stop 127 t25181 t25192)
(.stop 127 t25180 t25192))))))))
(.left false 750000000000000000000000000
(.right false 566250000000000000000000000
(.left true 176250000000000000000000000
(.right false 471875000000000000000000000
(.left false 625000000000000000000000000
(.stop 127 t25160 t25193)
(.left true 102812500000000000000000000
(.stop 95 t25214 t25193)
(.stop 95 t25213 t25193)))
(.left false 625000000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t25216 t25194)
(.stop 95 t25215 t25194))
(.left true 102812500000000000000000000
(.stop 95 t25214 t25194)
(.stop 95 t25213 t25194))))
(.right false 471875000000000000000000000
(.left false 625000000000000000000000000
(.right false 424687500000000000000000000
(.stop 127 t25159 t25209)
(.stop 159 t25159 t25210))
(.left true 220312500000000000000000000
(.stop 159 t25172 t25193)
(.right false 424687500000000000000000000
(.stop 127 t25171 t25209)
(.stop 127 t25171 t25210))))
(.left false 625000000000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t25212 t25194)
(.stop 159 t25211 t25194))
(.left true 220312500000000000000000000
(.stop 127 t25172 t25194)
(.stop 159 t25171 t25194)))))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t25174 t25201)
(.stop 95 t25174 t25202))
(.left false 625000000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t25215 t25201)
(.stop 95 t25215 t25202))
(.stop 159 t25213 t25217)))
(.left false 625000000000000000000000000
(.right false 660625000000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t25212 t25201)
(.stop 127 t25211 t25201))
(.left true 220312500000000000000000000
(.stop 127 t25212 t25202)
(.stop 127 t25211 t25202)))
(.right false 660625000000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t25172 t25201)
(.stop 127 t25171 t25201))
(.left true 220312500000000000000000000
(.stop 127 t25172 t25202)
(.stop 127 t25171 t25202))))))
(.right false 566250000000000000000000000
(.left true 176250000000000000000000000
(.right false 471875000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t25183 t25193)
(.left false 875000000000000000000000000
(.stop 95 t25207 t25193)
(.stop 95 t25205 t25193)))
(.left true 102812500000000000000000000
(.stop 95 t25183 t25194)
(.left false 875000000000000000000000000
(.stop 95 t25207 t25194)
(.stop 95 t25205 t25194))))
(.right false 471875000000000000000000000
(.left false 875000000000000000000000000
(.left true 220312500000000000000000000
(.stop 159 t25179 t25193)
(.right false 424687500000000000000000000
(.stop 127 t25178 t25209)
(.stop 127 t25178 t25210)))
(.left true 220312500000000000000000000
(.stop 159 t25181 t25193)
(.right false 424687500000000000000000000
(.stop 127 t25180 t25209)
(.stop 127 t25180 t25210))))
(.left false 875000000000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t25179 t25194)
(.stop 159 t25178 t25194))
(.left true 220312500000000000000000000
(.stop 127 t25181 t25194)
(.stop 159 t25180 t25194)))))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t25183 t25201)
(.stop 95 t25183 t25202))
(.left false 875000000000000000000000000
(.stop 159 t25207 t25217)
(.stop 159 t25205 t25217)))
(.right false 660625000000000000000000000
(.left false 875000000000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t25179 t25201)
(.stop 127 t25178 t25201))
(.left true 220312500000000000000000000
(.stop 127 t25181 t25201)
(.stop 127 t25180 t25201)))
(.left false 875000000000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t25179 t25202)
(.stop 127 t25178 t25202))
(.left true 220312500000000000000000000
(.stop 127 t25181 t25202)
(.stop 127 t25180 t25202)))))))))

theorem tree10_ok : Route.test 92 359 61130661128479 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1426250000000000000000000000
(.left false 250000000000000000000000000
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t25218 t25129)
(.left true 309453125000000000000000000
(.stop 47 t25219 t25129)
(.stop 47 t25220 t25129)))
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t25221 t25131)
(.stop 63 t25222 t25131))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t25219 t25133)
(.stop 63 t25219 t25134))
(.left true 402519531250000000000000000
(.stop 95 t25223 t25131)
(.stop 63 t25224 t25131)))))
(.left true 905078125000000000000000000
(.left false 125000000000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t25225 t25129)
(.stop 47 t25225 t25131))
(.right false 188750000000000000000000000
(.stop 47 t25226 t25129)
(.stop 63 t25226 t25131)))
(.left false 125000000000000000000000000
(.stop 31 t25227 t25228)
(.stop 31 t25229 t25228))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t25221 t25141)
(.stop 63 t25221 t25140))
(.left true 402519531250000000000000000
(.stop 63 t25230 t25139)
(.stop 63 t25231 t25139)))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t25219 t25141)
(.right false 471875000000000000000000000
(.stop 63 t25219 t25145)
(.stop 95 t25219 t25146)))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.stop 63 t25223 t25141)
(.stop 95 t25223 t25140))
(.right false 471875000000000000000000000
(.stop 63 t25224 t25232)
(.stop 63 t25224 t25233)))))
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t25221 t25144)
(.stop 95 t25221 t25143))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.stop 63 t25230 t25144)
(.stop 63 t25230 t25143))
(.stop 63 t25231 t25142)))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t25219 t25144)
(.left false 187500000000000000000000000
(.stop 95 t25234 t25143)
(.stop 95 t25235 t25143)))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.stop 63 t25223 t25144)
(.left false 187500000000000000000000000
(.stop 63 t25236 t25143)
(.stop 95 t25237 t25143)))
(.left false 187500000000000000000000000
(.stop 63 t25238 t25142)
(.right true 176250000000000000000000000
(.stop 63 t25239 t25144)
(.stop 63 t25239 t25143)))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t25225 t25139)
(.left true 700332031250000000000000000
(.stop 63 t25240 t25139)
(.stop 47 t25241 t25139)))
(.left false 125000000000000000000000000
(.left true 700332031250000000000000000
(.stop 63 t25242 t25142)
(.stop 47 t25243 t25142))
(.left true 700332031250000000000000000
(.left false 187500000000000000000000000
(.stop 47 t25244 t25142)
(.stop 63 t25245 t25142))
(.stop 47 t25241 t25142))))
(.left false 125000000000000000000000000
(.right false 566250000000000000000000000
(.stop 31 t25227 t25139)
(.stop 47 t25227 t25142))
(.right false 566250000000000000000000000
(.stop 47 t25229 t25139)
(.stop 47 t25229 t25142))))))
(.left true 532812500000000000000000000
(.right false 377500000000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t25246 t25129)
(.stop 95 t25247 t25129))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t25246 t25133)
(.right true 176250000000000000000000000
(.stop 63 t25246 t25138)
(.stop 95 t25246 t25137)))
(.right false 283125000000000000000000000
(.left true 402519531250000000000000000
(.stop 63 t25248 t25133)
(.stop 63 t25249 t25133))
(.left true 402519531250000000000000000
(.stop 95 t25248 t25134)
(.stop 63 t25249 t25134)))))
(.right false 188750000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t25250 t25129)
(.left true 402519531250000000000000000
(.stop 95 t25251 t25129)
(.stop 95 t25252 t25129)))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.stop 95 t25250 t25133)
(.right true 176250000000000000000000000
(.stop 95 t25250 t25138)
(.stop 95 t25250 t25137)))
(.right false 283125000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t25251 t25133)
(.stop 95 t25252 t25133))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.stop 95 t25251 t25138)
(.stop 95 t25251 t25137))
(.left false 437500000000000000000000000
(.stop 63 t25253 t25134)
(.stop 95 t25254 t25134)))))))
(.right false 566250000000000000000000000
(.left false 375000000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t25246 t25150)
(.stop 95 t25246 t25149))
(.right false 471875000000000000000000000
(.stop 95 t25246 t25145)
(.stop 95 t25246 t25146)))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t25255 t25141)
(.stop 95 t25256 t25141))
(.right false 471875000000000000000000000
(.stop 95 t25248 t25145)
(.left false 312500000000000000000000000
(.stop 63 t25255 t25146)
(.stop 95 t25256 t25146))))
(.left false 312500000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t25257 t25232)
(.stop 63 t25257 t25233))
(.right true 176250000000000000000000000
(.stop 63 t25258 t25141)
(.stop 95 t25258 t25140)))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t25250 t25150)
(.stop 95 t25250 t25149))
(.right false 471875000000000000000000000
(.stop 95 t25250 t25145)
(.stop 127 t25250 t25146)))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.stop 63 t25251 t25150)
(.right false 471875000000000000000000000
(.stop 95 t25251 t25261)
(.stop 95 t25251 t25262)))
(.left false 437500000000000000000000000
(.stop 95 t25253 t25141)
(.stop 159 t25254 t25141)))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t25259 t25145)
(.stop 95 t25260 t25145))
(.left false 437500000000000000000000000
(.stop 95 t25259 t25146)
(.stop 95 t25260 t25146)))
(.right false 471875000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t25253 t25145)
(.stop 95 t25254 t25145))
(.left false 437500000000000000000000000
(.stop 95 t25253 t25146)
(.stop 95 t25254 t25146)))))))
(.left false 375000000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t25246 t25176)
(.stop 95 t25246 t25175))
(.left false 312500000000000000000000000
(.stop 95 t25263 t25143)
(.stop 127 t25264 t25143)))
(.left false 312500000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t25265 t25144)
(.left true 402519531250000000000000000
(.stop 95 t25255 t25143)
(.stop 95 t25257 t25143)))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t25256 t25144)
(.stop 63 t25258 t25144))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 95 t25256 t25153)
(.stop 95 t25256 t25154))
(.stop 127 t25258 t25143)))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t25250 t25176)
(.stop 95 t25250 t25175))
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t25266 t25153)
(.stop 95 t25266 t25154))
(.right false 660625000000000000000000000
(.stop 95 t25267 t25153)
(.stop 95 t25267 t25154))))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.stop 63 t25251 t25176)
(.stop 127 t25251 t25175))
(.left false 437500000000000000000000000
(.stop 95 t25253 t25144)
(.right true 102812500000000000000000000
(.stop 63 t25254 t25176)
(.stop 95 t25254 t25175))))
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t25259 t25153)
(.stop 95 t25259 t25154))
(.right false 660625000000000000000000000
(.stop 95 t25260 t25153)
(.stop 127 t25260 t25154)))
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t25253 t25153)
(.stop 95 t25253 t25154))
(.right false 660625000000000000000000000
(.stop 127 t25254 t25153)
(.left true 463012695312500000000000000
(.stop 95 t25268 t25154)
(.stop 95 t25269 t25154))))))))))
(.right false 377500000000000000000000000
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.stop 63 t25270 t25129)
(.left true 700332031250000000000000000
(.stop 63 t25271 t25131)
(.stop 47 t25272 t25131)))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.stop 63 t25273 t25129)
(.stop 47 t25274 t25129))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.stop 63 t25273 t25133)
(.left false 437500000000000000000000000
(.stop 63 t25275 t25134)
(.stop 63 t25276 t25134)))
(.stop 63 t25274 t25131))))
(.left false 375000000000000000000000000
(.stop 47 t25277 t25228)
(.left true 1147050781250000000000000000
(.stop 47 t25278 t25228)
(.stop 31 t25279 t25228))))
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.stop 63 t25280 t25139)
(.stop 127 t25281 t25139))
(.stop 47 t25272 t25139))
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.right true 176250000000000000000000000
(.stop 47 t25280 t25144)
(.stop 63 t25280 t25143))
(.right true 176250000000000000000000000
(.stop 63 t25281 t25144)
(.stop 95 t25281 t25143)))
(.stop 63 t25272 t25142)))
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.left false 437500000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t25275 t25232)
(.stop 95 t25275 t25233))
(.right true 176250000000000000000000000
(.stop 95 t25276 t25141)
(.right false 471875000000000000000000000
(.stop 63 t25276 t25145)
(.stop 95 t25276 t25146))))
(.left false 437500000000000000000000000
(.stop 47 t25282 t25139)
(.stop 63 t25283 t25139)))
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t25275 t25144)
(.stop 95 t25276 t25144))
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.stop 63 t25275 t25153)
(.stop 95 t25275 t25154))
(.right false 660625000000000000000000000
(.stop 95 t25276 t25153)
(.stop 127 t25276 t25154))))
(.left false 437500000000000000000000000
(.stop 63 t25282 t25142)
(.right true 176250000000000000000000000
(.stop 47 t25283 t25144)
(.stop 63 t25283 t25143))))))
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.stop 47 t25277 t25139)
(.stop 47 t25277 t25142))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t25278 t25139)
(.stop 31 t25279 t25139))
(.left true 1147050781250000000000000000
(.stop 47 t25278 t25142)
(.stop 31 t25279 t25142))))))))
(.left true 2915312500000000000000000000
(.left false 250000000000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.stop 31 t25284 t25228)
(.stop 31 t25284 t25285))
(.stop 23 t25286 t25287))
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.stop 47 t25288 t25228)
(.left false 375000000000000000000000000
(.stop 31 t25289 t25285)
(.stop 31 t25290 t25285)))
(.stop 47 t25291 t25287)))
(.left false 250000000000000000000000000
(.left true 3883203125000000000000000000
(.stop 23 t25292 t25287)
(.stop 15 t25293 t25287))
(.left true 3883203125000000000000000000
(.stop 23 t25294 t25287)
(.stop 15 t25295 t25287)))))
(.left true 1426250000000000000000000000
(.left false 750000000000000000000000000
(.left true 532812500000000000000000000
(.right false 377500000000000000000000000
(.right false 188750000000000000000000000
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t25296 t25156)
(.stop 95 t25296 t25157))
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.stop 63 t25297 t25156)
(.stop 63 t25298 t25156))
(.left true 402519531250000000000000000
(.stop 95 t25297 t25157)
(.stop 95 t25298 t25157))))
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t25299 t25156)
(.stop 95 t25299 t25157))
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t25300 t25156)
(.left false 687500000000000000000000000
(.stop 63 t25301 t25156)
(.stop 95 t25302 t25156)))
(.left true 402519531250000000000000000
(.left false 687500000000000000000000000
(.stop 95 t25303 t25157)
(.stop 95 t25304 t25157))
(.left false 687500000000000000000000000
(.stop 95 t25301 t25157)
(.right true 176250000000000000000000000
(.stop 95 t25302 t25306)
(.stop 95 t25302 t25305)))))))
(.left false 625000000000000000000000000
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t25296 t25308)
(.stop 95 t25296 t25307))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.stop 95 t25297 t25308)
(.stop 95 t25297 t25307))
(.left false 562500000000000000000000000
(.stop 95 t25309 t25133)
(.stop 127 t25310 t25133))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t25296 t25138)
(.stop 95 t25296 t25137))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.stop 127 t25297 t25138)
(.left false 562500000000000000000000000
(.stop 63 t25309 t25138)
(.stop 95 t25310 t25138)))
(.left true 402519531250000000000000000
(.stop 159 t25297 t25137)
(.left false 562500000000000000000000000
(.stop 95 t25309 t25137)
(.stop 95 t25310 t25137))))))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t25299 t25308)
(.stop 95 t25299 t25307))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t25303 t25308)
(.stop 95 t25304 t25308))
(.right false 235937500000000000000000000
(.stop 95 t25300 t25311)
(.stop 95 t25300 t25312)))
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t25301 t25308)
(.right true 102812500000000000000000000
(.stop 95 t25302 t25314)
(.stop 95 t25302 t25313)))
(.left false 687500000000000000000000000
(.stop 95 t25301 t25307)
(.right false 235937500000000000000000000
(.stop 95 t25302 t25311)
(.stop 95 t25302 t25312))))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t25299 t25138)
(.stop 127 t25299 t25137))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.stop 95 t25300 t25318)
(.stop 95 t25300 t25317))
(.left false 687500000000000000000000000
(.stop 127 t25301 t25138)
(.right true 102812500000000000000000000
(.stop 95 t25302 t25318)
(.stop 95 t25302 t25317))))
(.left true 402519531250000000000000000
(.left false 687500000000000000000000000
(.stop 127 t25303 t25137)
(.stop 127 t25304 t25137))
(.left false 687500000000000000000000000
(.stop 127 t25301 t25137)
(.left true 463012695312500000000000000
(.stop 127 t25315 t25137)
(.stop 127 t25316 t25137)))))))))
(.right false 566250000000000000000000000
(.left false 625000000000000000000000000
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t25296 t25150)
(.stop 127 t25296 t25149))
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.stop 95 t25297 t25150)
(.right false 471875000000000000000000000
(.stop 95 t25297 t25261)
(.stop 95 t25297 t25262)))
(.right true 102812500000000000000000000
(.stop 127 t25298 t25150)
(.right false 471875000000000000000000000
(.stop 127 t25298 t25261)
(.left false 562500000000000000000000000
(.stop 95 t25309 t25262)
(.stop 95 t25310 t25262))))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 127 t25296 t25145)
(.stop 127 t25296 t25146))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.left false 562500000000000000000000000
(.stop 95 t25319 t25145)
(.stop 127 t25320 t25145))
(.left false 562500000000000000000000000
(.stop 95 t25309 t25145)
(.stop 127 t25310 t25145)))
(.left true 402519531250000000000000000
(.left false 562500000000000000000000000
(.stop 127 t25319 t25146)
(.stop 127 t25320 t25146))
(.left false 562500000000000000000000000
(.stop 127 t25309 t25146)
(.left true 463012695312500000000000000
(.stop 95 t25321 t25146)
(.stop 95 t25322 t25146)))))))
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t25299 t25150)
(.right false 471875000000000000000000000
(.stop 95 t25299 t25261)
(.stop 95 t25299 t25262)))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.stop 95 t25300 t25327)
(.stop 95 t25300 t25328))
(.left false 687500000000000000000000000
(.stop 95 t25301 t25150)
(.right false 471875000000000000000000000
(.stop 95 t25302 t25327)
(.stop 95 t25302 t25328))))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.stop 95 t25300 t25261)
(.stop 127 t25300 t25262))
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t25301 t25261)
(.stop 95 t25302 t25261))
(.left false 687500000000000000000000000
(.stop 95 t25301 t25262)
(.stop 127 t25302 t25262))))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 127 t25299 t25145)
(.right true 220312500000000000000000000
(.stop 95 t25299 t25324)
(.stop 127 t25299 t25323)))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.left false 687500000000000000000000000
(.stop 127 t25303 t25145)
(.stop 127 t25304 t25145))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t25325 t25145)
(.stop 95 t25326 t25145))
(.left true 463012695312500000000000000
(.stop 127 t25315 t25145)
(.stop 127 t25316 t25145))))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.stop 127 t25300 t25324)
(.stop 191 t25300 t25323))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t25325 t25146)
(.stop 127 t25326 t25146))
(.right true 220312500000000000000000000
(.stop 159 t25302 t25324)
(.stop 191 t25302 t25323))))))))
(.left false 625000000000000000000000000
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t25296 t25176)
(.stop 95 t25296 t25175))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t25297 t25176)
(.stop 127 t25298 t25176))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 95 t25297 t25334)
(.stop 95 t25297 t25335))
(.left false 562500000000000000000000000
(.stop 95 t25309 t25175)
(.right false 660625000000000000000000000
(.stop 95 t25310 t25334)
(.stop 95 t25310 t25335))))))
(.left true 309453125000000000000000000
(.right true 220312500000000000000000000
(.stop 191 t25296 t25170)
(.right false 660625000000000000000000000
(.stop 127 t25296 t25329)
(.stop 127 t25296 t25330)))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t25319 t25153)
(.stop 127 t25320 t25153))
(.left false 562500000000000000000000000
(.right true 220312500000000000000000000
(.stop 95 t25319 t25331)
(.stop 127 t25319 t25330))
(.right true 220312500000000000000000000
(.stop 127 t25320 t25331)
(.stop 127 t25320 t25330))))
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t25332 t25153)
(.stop 95 t25333 t25153))
(.left true 463012695312500000000000000
(.stop 127 t25332 t25154)
(.stop 127 t25333 t25154)))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t25321 t25153)
(.stop 127 t25322 t25153))
(.left true 463012695312500000000000000
(.stop 127 t25321 t25154)
(.stop 127 t25322 t25154)))))))
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t25299 t25176)
(.stop 127 t25299 t25175))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.stop 127 t25300 t25176)
(.left false 687500000000000000000000000
(.stop 95 t25301 t25176)
(.stop 127 t25302 t25176)))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 127 t25300 t25334)
(.stop 127 t25300 t25335))
(.left false 687500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t25301 t25334)
(.stop 95 t25301 t25335))
(.right false 660625000000000000000000000
(.stop 127 t25302 t25334)
(.stop 127 t25302 t25335))))))
(.left true 309453125000000000000000000
(.right true 220312500000000000000000000
(.stop 191 t25299 t25170)
(.right false 660625000000000000000000000
(.stop 127 t25299 t25329)
(.stop 127 t25299 t25330)))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.stop 159 t25300 t25336)
(.stop 159 t25300 t25331))
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t25303 t25329)
(.stop 127 t25304 t25329))
(.left false 687500000000000000000000000
(.stop 127 t25303 t25330)
(.stop 127 t25304 t25330))))
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.right true 220312500000000000000000000
(.stop 159 t25301 t25336)
(.left true 463012695312500000000000000
(.stop 127 t25325 t25329)
(.stop 127 t25326 t25329)))
(.right true 220312500000000000000000000
(.stop 191 t25302 t25336)
(.left true 463012695312500000000000000
(.stop 127 t25315 t25329)
(.stop 127 t25316 t25329))))
(.right true 220312500000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t25301 t25331)
(.stop 191 t25302 t25331))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t25325 t25330)
(.stop 127 t25326 t25330))
(.left true 463012695312500000000000000
(.stop 127 t25315 t25330)
(.stop 127 t25316 t25330)))))))))))
(.right false 377500000000000000000000000
(.left true 905078125000000000000000000
(.left false 625000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.left false 562500000000000000000000000
(.stop 63 t25337 t25129)
(.stop 95 t25338 t25129))
(.stop 63 t25339 t25129))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t25337 t25133)
(.stop 95 t25338 t25133))
(.left false 562500000000000000000000000
(.stop 95 t25337 t25134)
(.right true 176250000000000000000000000
(.stop 95 t25338 t25138)
(.stop 95 t25338 t25137))))
(.left false 562500000000000000000000000
(.stop 63 t25340 t25131)
(.right false 283125000000000000000000000
(.stop 47 t25341 t25133)
(.stop 63 t25341 t25134)))))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t25342 t25156)
(.stop 95 t25343 t25156))
(.left false 687500000000000000000000000
(.stop 95 t25342 t25157)
(.left true 611918945312500000000000000
(.stop 95 t25344 t25157)
(.stop 63 t25345 t25157))))
(.left false 687500000000000000000000000
(.stop 63 t25346 t25129)
(.stop 95 t25347 t25129)))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 687500000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t25342 t25308)
(.stop 95 t25342 t25307))
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t25344 t25308)
(.stop 63 t25345 t25308))
(.left true 611918945312500000000000000
(.stop 95 t25344 t25307)
(.stop 95 t25345 t25307))))
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t25342 t25138)
(.left true 611918945312500000000000000
(.stop 95 t25344 t25138)
(.stop 95 t25345 t25138)))
(.left false 687500000000000000000000000
(.stop 127 t25342 t25137)
(.left true 611918945312500000000000000
(.stop 95 t25344 t25137)
(.stop 95 t25345 t25137)))))
(.right false 283125000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t25346 t25133)
(.stop 95 t25347 t25133))
(.left false 687500000000000000000000000
(.stop 95 t25346 t25134)
(.left true 798051757812500000000000000
(.stop 95 t25348 t25134)
(.stop 63 t25349 t25134)))))))
(.left false 625000000000000000000000000
(.left true 1147050781250000000000000000
(.stop 63 t25350 t25228)
(.stop 31 t25351 t25228))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.stop 47 t25352 t25129)
(.stop 63 t25352 t25131))
(.stop 47 t25353 t25228))))
(.left true 905078125000000000000000000
(.left false 625000000000000000000000000
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.left false 562500000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t25337 t25356)
(.stop 95 t25337 t25357))
(.right false 471875000000000000000000000
(.stop 95 t25338 t25356)
(.stop 95 t25338 t25357)))
(.right false 471875000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t25337 t25145)
(.stop 95 t25338 t25145))
(.left false 562500000000000000000000000
(.stop 95 t25337 t25146)
(.left true 611918945312500000000000000
(.stop 95 t25354 t25146)
(.stop 95 t25355 t25146)))))
(.left false 562500000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t25340 t25232)
(.stop 63 t25340 t25233))
(.right true 176250000000000000000000000
(.stop 63 t25341 t25141)
(.right false 471875000000000000000000000
(.stop 63 t25341 t25145)
(.stop 63 t25341 t25146)))))
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t25337 t25176)
(.stop 95 t25337 t25175))
(.right true 102812500000000000000000000
(.stop 63 t25338 t25176)
(.left true 611918945312500000000000000
(.stop 95 t25354 t25175)
(.stop 95 t25355 t25175))))
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.stop 159 t25337 t25153)
(.left true 611918945312500000000000000
(.stop 95 t25358 t25154)
(.stop 95 t25359 t25154)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t25354 t25153)
(.stop 95 t25355 t25153))
(.left true 611918945312500000000000000
(.stop 127 t25354 t25154)
(.stop 95 t25355 t25154)))))
(.right true 176250000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t25340 t25144)
(.stop 95 t25341 t25144))
(.left false 562500000000000000000000000
(.stop 95 t25340 t25143)
(.left true 798051757812500000000000000
(.stop 95 t25360 t25143)
(.stop 63 t25361 t25143))))))
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t25342 t25150)
(.left true 611918945312500000000000000
(.stop 95 t25344 t25150)
(.stop 95 t25345 t25150)))
(.left false 687500000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t25342 t25261)
(.stop 95 t25342 t25262))
(.right false 471875000000000000000000000
(.stop 127 t25343 t25261)
(.stop 127 t25343 t25262))))
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t25362 t25145)
(.stop 95 t25363 t25145))
(.left true 611918945312500000000000000
(.stop 127 t25344 t25145)
(.stop 95 t25345 t25145)))
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t25362 t25146)
(.stop 95 t25363 t25146))
(.left true 611918945312500000000000000
(.stop 127 t25344 t25146)
(.stop 95 t25345 t25146)))))
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t25364 t25141)
(.stop 47 t25365 t25141))
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.stop 63 t25348 t25356)
(.stop 63 t25348 t25357))
(.stop 63 t25349 t25141)))
(.left false 687500000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t25346 t25145)
(.stop 95 t25346 t25146))
(.right false 471875000000000000000000000
(.stop 95 t25347 t25145)
(.stop 127 t25347 t25146)))))
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t25342 t25176)
(.left true 611918945312500000000000000
(.stop 95 t25344 t25176)
(.stop 95 t25345 t25176)))
(.left false 687500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t25342 t25334)
(.stop 95 t25342 t25335))
(.right false 660625000000000000000000000
(.stop 127 t25343 t25334)
(.stop 127 t25343 t25335))))
(.left false 687500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t25362 t25153)
(.stop 95 t25363 t25153))
(.left true 611918945312500000000000000
(.stop 127 t25362 t25154)
(.stop 95 t25363 t25154)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t25344 t25153)
(.stop 127 t25345 t25153))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t25344 t25331)
(.stop 127 t25344 t25330))
(.stop 127 t25345 t25154)))))
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t25364 t25144)
(.stop 63 t25365 t25144))
(.right true 102812500000000000000000000
(.stop 95 t25347 t25176)
(.left true 798051757812500000000000000
(.stop 95 t25348 t25175)
(.stop 63 t25349 t25175))))
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.stop 127 t25364 t25143)
(.stop 63 t25365 t25143))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t25348 t25153)
(.stop 95 t25348 t25154))
(.stop 95 t25349 t25143)))))))
(.left false 625000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t25350 t25139)
(.stop 31 t25351 t25139))
(.left true 1147050781250000000000000000
(.stop 63 t25350 t25142)
(.stop 31 t25351 t25142)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 687500000000000000000000000
(.stop 47 t25366 t25139)
(.stop 63 t25367 t25139))
(.stop 47 t25353 t25139))
(.left true 1147050781250000000000000000
(.left false 687500000000000000000000000
(.stop 63 t25366 t25142)
(.stop 63 t25367 t25142))
(.stop 47 t25353 t25142)))))))
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.stop 95 t25368 t25156)
(.stop 95 t25368 t25157))
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.left false 812500000000000000000000000
(.stop 95 t25369 t25156)
(.stop 95 t25370 t25156))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t25371 t25156)
(.stop 95 t25372 t25156))
(.left true 463012695312500000000000000
(.stop 95 t25373 t25156)
(.right false 47187500000000000000000000
(.stop 95 t25374 t25375)
(.stop 95 t25374 t25376)))))
(.left true 402519531250000000000000000
(.left false 812500000000000000000000000
(.stop 159 t25369 t25157)
(.right true 176250000000000000000000000
(.stop 95 t25370 t25306)
(.stop 95 t25370 t25305)))
(.left false 812500000000000000000000000
(.right true 176250000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t25371 t25306)
(.stop 95 t25372 t25306))
(.right false 141562500000000000000000000
(.stop 95 t25377 t25378)
(.stop 95 t25377 t25379)))
(.right true 176250000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t25373 t25306)
(.right false 141562500000000000000000000
(.stop 95 t25374 t25380)
(.stop 95 t25374 t25381)))
(.right false 141562500000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t25373 t25378)
(.stop 95 t25374 t25378))
(.left true 463012695312500000000000000
(.stop 95 t25373 t25379)
(.stop 95 t25374 t25379))))))))
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.stop 95 t25382 t25156)
(.stop 95 t25382 t25157))
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.left false 937500000000000000000000000
(.stop 95 t25383 t25156)
(.stop 95 t25384 t25156))
(.left false 937500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t25385 t25156)
(.right false 47187500000000000000000000
(.stop 127 t25386 t25375)
(.left false 906250000000000000000000000
(.stop 95 t25387 t25376)
(.stop 95 t25388 t25376))))
(.left true 463012695312500000000000000
(.right false 47187500000000000000000000
(.stop 95 t25389 t25375)
(.stop 95 t25389 t25376))
(.right false 47187500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t25390 t25375)
(.left true 496749267578125000000000000
(.stop 95 t25391 t25375)
(.stop 95 t25392 t25375)))
(.left false 968750000000000000000000000
(.left true 496749267578125000000000000
(.stop 95 t25393 t25376)
(.stop 95 t25394 t25376))
(.left true 496749267578125000000000000
(.stop 95 t25391 t25376)
(.right true 176250000000000000000000000
(.stop 95 t25392 t25396)
(.stop 95 t25392 t25395))))))))
(.left true 402519531250000000000000000
(.left false 937500000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t25383 t25306)
(.stop 95 t25383 t25305))
(.right true 176250000000000000000000000
(.stop 95 t25384 t25306)
(.stop 127 t25384 t25305)))
(.left false 937500000000000000000000000
(.right true 176250000000000000000000000
(.left true 463012695312500000000000000
(.right false 141562500000000000000000000
(.stop 95 t25385 t25380)
(.stop 95 t25385 t25381))
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t25387 t25380)
(.stop 95 t25388 t25380))
(.right true 102812500000000000000000000
(.stop 95 t25386 t25398)
(.stop 127 t25386 t25397))))
(.right false 141562500000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t25385 t25378)
(.left false 906250000000000000000000000
(.stop 95 t25387 t25378)
(.stop 95 t25388 t25378)))
(.left true 463012695312500000000000000
(.stop 95 t25385 t25379)
(.stop 127 t25386 t25379))))
(.right true 176250000000000000000000000
(.left true 463012695312500000000000000
(.right false 141562500000000000000000000
(.stop 95 t25389 t25380)
(.stop 127 t25389 t25381))
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t25390 t25401)
(.stop 95 t25390 t25400))
(.right true 102812500000000000000000000
(.stop 127 t25399 t25401)
(.stop 127 t25399 t25400)))
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t25390 t25398)
(.left true 496749267578125000000000000
(.stop 95 t25391 t25398)
(.stop 95 t25392 t25398)))
(.left false 968750000000000000000000000
(.stop 95 t25390 t25397)
(.stop 127 t25399 t25397)))))
(.right false 141562500000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t25389 t25378)
(.left false 968750000000000000000000000
(.stop 127 t25390 t25378)
(.left true 496749267578125000000000000
(.stop 95 t25391 t25378)
(.stop 95 t25392 t25378))))
(.left true 463012695312500000000000000
(.stop 95 t25389 t25379)
(.left false 968750000000000000000000000
(.stop 127 t25390 t25379)
(.stop 127 t25399 t25379))))))))))
(.left false 875000000000000000000000000
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t25368 t25308)
(.stop 95 t25368 t25307))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.stop 95 t25402 t25314)
(.left false 812500000000000000000000000
(.stop 95 t25369 t25313)
(.stop 95 t25370 t25313)))
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t25377 t25314)
(.left true 463012695312500000000000000
(.stop 95 t25371 t25313)
(.stop 95 t25372 t25313)))
(.right true 102812500000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t25373 t25314)
(.stop 95 t25374 t25314))
(.left true 463012695312500000000000000
(.stop 95 t25373 t25313)
(.stop 127 t25374 t25313)))))
(.left true 402519531250000000000000000
(.right false 235937500000000000000000000
(.stop 127 t25402 t25311)
(.stop 127 t25402 t25312))
(.left false 812500000000000000000000000
(.right false 235937500000000000000000000
(.stop 127 t25377 t25311)
(.stop 127 t25377 t25312))
(.right false 235937500000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t25373 t25311)
(.stop 95 t25374 t25311))
(.left true 463012695312500000000000000
(.stop 95 t25373 t25312)
(.stop 127 t25374 t25312)))))))
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.stop 127 t25368 t25138)
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.stop 95 t25402 t25318)
(.stop 127 t25402 t25317))
(.right true 102812500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t25377 t25318)
(.left true 463012695312500000000000000
(.stop 95 t25373 t25318)
(.stop 95 t25374 t25318)))
(.left false 812500000000000000000000000
(.stop 159 t25377 t25317)
(.left true 463012695312500000000000000
(.stop 95 t25373 t25317)
(.stop 127 t25374 t25317))))))
(.left true 309453125000000000000000000
(.stop 127 t25368 t25137)
(.left true 402519531250000000000000000
(.right false 330312500000000000000000000
(.stop 127 t25402 t25403)
(.stop 127 t25402 t25404))
(.left false 812500000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t25377 t25403)
(.left true 463012695312500000000000000
(.stop 95 t25371 t25404)
(.stop 95 t25372 t25404)))
(.right false 330312500000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t25373 t25403)
(.stop 127 t25374 t25403))
(.left true 463012695312500000000000000
(.stop 95 t25373 t25404)
(.stop 127 t25374 t25404))))))))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t25382 t25308)
(.stop 127 t25382 t25307))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t25383 t25314)
(.stop 95 t25384 t25314))
(.left false 937500000000000000000000000
(.stop 95 t25383 t25313)
(.stop 95 t25384 t25313)))
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t25385 t25314)
(.left false 906250000000000000000000000
(.stop 95 t25387 t25314)
(.stop 127 t25388 t25314)))
(.left true 463012695312500000000000000
(.stop 127 t25385 t25313)
(.right false 235937500000000000000000000
(.stop 127 t25386 t25407)
(.stop 127 t25386 t25408))))
(.right true 102812500000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t25389 t25314)
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t25390 t25410)
(.stop 127 t25390 t25409))
(.right true 55078125000000000000000000
(.left true 496749267578125000000000000
(.stop 95 t25391 t25410)
(.stop 95 t25392 t25410))
(.right false 235937500000000000000000000
(.stop 95 t25399 t25411)
(.stop 95 t25399 t25412)))))
(.left true 463012695312500000000000000
(.stop 159 t25389 t25313)
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t25390 t25407)
(.stop 127 t25399 t25407))
(.left false 968750000000000000000000000
(.stop 127 t25390 t25408)
(.stop 127 t25399 t25408)))))))
(.left true 402519531250000000000000000
(.right false 235937500000000000000000000
(.stop 127 t25405 t25311)
(.stop 127 t25405 t25312))
(.left false 937500000000000000000000000
(.right false 235937500000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t25385 t25311)
(.stop 127 t25386 t25311))
(.left true 463012695312500000000000000
(.stop 95 t25385 t25312)
(.stop 127 t25386 t25312)))
(.right false 235937500000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t25389 t25311)
(.left false 968750000000000000000000000
(.stop 127 t25390 t25311)
(.stop 127 t25399 t25311)))
(.left true 463012695312500000000000000
(.stop 95 t25389 t25312)
(.stop 159 t25406 t25312)))))))
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.stop 159 t25382 t25138)
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t25383 t25318)
(.stop 95 t25384 t25318))
(.left false 937500000000000000000000000
(.stop 95 t25383 t25317)
(.stop 95 t25384 t25317)))
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t25385 t25318)
(.right true 55078125000000000000000000
(.stop 95 t25386 t25416)
(.stop 127 t25386 t25415)))
(.left true 463012695312500000000000000
(.stop 127 t25389 t25318)
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t25390 t25416)
(.left true 496749267578125000000000000
(.stop 95 t25391 t25416)
(.stop 95 t25392 t25416)))
(.left false 968750000000000000000000000
(.stop 95 t25390 t25415)
(.stop 127 t25399 t25415)))))
(.left false 937500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t25385 t25317)
(.right false 330312500000000000000000000
(.stop 127 t25386 t25413)
(.stop 127 t25386 t25414)))
(.left true 463012695312500000000000000
(.stop 127 t25389 t25317)
(.right false 330312500000000000000000000
(.stop 127 t25406 t25413)
(.stop 127 t25406 t25414)))))))
(.left true 309453125000000000000000000
(.stop 127 t25382 t25137)
(.left true 402519531250000000000000000
(.right false 330312500000000000000000000
(.stop 127 t25405 t25403)
(.stop 159 t25405 t25404))
(.left false 937500000000000000000000000
(.right false 330312500000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t25385 t25403)
(.stop 127 t25386 t25403))
(.left true 463012695312500000000000000
(.stop 127 t25385 t25404)
(.stop 127 t25386 t25404)))
(.right false 330312500000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t25389 t25403)
(.stop 127 t25406 t25403))
(.left true 463012695312500000000000000
(.stop 127 t25389 t25404)
(.stop 159 t25406 t25404))))))))))
(.left true 905078125000000000000000000
(.left false 875000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t25417 t25156)
(.stop 63 t25418 t25156))
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.stop 95 t25419 t25375)
(.stop 95 t25419 t25376))
(.stop 95 t25420 t25156)))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.stop 95 t25417 t25421)
(.stop 95 t25417 t25422))
(.stop 95 t25418 t25157))
(.left true 611918945312500000000000000
(.right true 176250000000000000000000000
(.right false 141562500000000000000000000
(.stop 95 t25419 t25380)
(.stop 95 t25419 t25381))
(.right false 141562500000000000000000000
(.stop 95 t25419 t25378)
(.stop 95 t25419 t25379)))
(.right false 141562500000000000000000000
(.stop 95 t25420 t25421)
(.right true 176250000000000000000000000
(.stop 95 t25420 t25381)
(.stop 95 t25420 t25379))))))
(.left false 812500000000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t25423 t25156)
(.stop 95 t25423 t25157))
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.stop 63 t25424 t25156)
(.stop 63 t25425 t25156))
(.left true 798051757812500000000000000
(.stop 95 t25424 t25157)
(.stop 63 t25425 t25157)))))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 812500000000000000000000000
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t25417 t25308)
(.stop 95 t25418 t25308))
(.left true 611918945312500000000000000
(.stop 159 t25417 t25307)
(.stop 95 t25418 t25307)))
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.stop 95 t25419 t25314)
(.stop 127 t25419 t25313))
(.right true 102812500000000000000000000
(.stop 95 t25420 t25314)
(.stop 127 t25420 t25313)))
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.stop 95 t25419 t25311)
(.stop 95 t25419 t25312))
(.right false 235937500000000000000000000
(.stop 95 t25420 t25311)
(.stop 95 t25420 t25312)))))
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.stop 95 t25417 t25318)
(.stop 95 t25417 t25317))
(.stop 127 t25418 t25138))
(.right true 102812500000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t25419 t25318)
(.stop 95 t25420 t25318))
(.left true 611918945312500000000000000
(.stop 127 t25419 t25317)
(.stop 127 t25420 t25317))))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t25417 t25137)
(.stop 127 t25418 t25137))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t25419 t25403)
(.stop 127 t25419 t25404))
(.right false 330312500000000000000000000
(.stop 95 t25420 t25403)
(.stop 127 t25420 t25404))))))
(.right false 283125000000000000000000000
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t25426 t25133)
(.stop 63 t25427 t25133))
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.stop 95 t25424 t25308)
(.stop 95 t25424 t25307))
(.stop 63 t25425 t25133)))
(.left false 812500000000000000000000000
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t25426 t25138)
(.stop 63 t25427 t25138))
(.stop 159 t25423 t25137))
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t25424 t25138)
(.stop 63 t25425 t25138))
(.left true 798051757812500000000000000
(.stop 95 t25424 t25137)
(.stop 63 t25425 t25137)))))))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t25428 t25375)
(.stop 95 t25429 t25375))
(.left false 906250000000000000000000000
(.stop 95 t25428 t25376)
(.stop 95 t25429 t25376)))
(.left false 906250000000000000000000000
(.stop 127 t25430 t25156)
(.right false 47187500000000000000000000
(.stop 95 t25431 t25375)
(.stop 127 t25431 t25376))))
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.stop 95 t25432 t25375)
(.stop 95 t25433 t25375))
(.left true 571202392578125000000000000
(.right false 23593750000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25434 t25435)
(.stop 95 t25436 t25435))
(.left false 984375000000000000000000000
(.stop 95 t25434 t25437)
(.stop 95 t25436 t25437)))
(.right false 23593750000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25438 t25435)
(.stop 127 t25439 t25435))
(.left false 984375000000000000000000000
(.stop 95 t25438 t25437)
(.left true 591269836425781250000000000
(.stop 95 t25440 t25437)
(.stop 95 t25441 t25437))))))
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.right true 176250000000000000000000000
(.stop 95 t25432 t25396)
(.stop 95 t25432 t25395))
(.right true 176250000000000000000000000
(.stop 95 t25433 t25396)
(.stop 95 t25433 t25395)))
(.left true 571202392578125000000000000
(.right true 176250000000000000000000000
(.right false 70781250000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25434 t25445)
(.stop 95 t25436 t25445))
(.left false 984375000000000000000000000
(.stop 95 t25434 t25446)
(.stop 127 t25436 t25446)))
(.right false 70781250000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25434 t25442)
(.stop 95 t25436 t25442))
(.stop 127 t25443 t25444)))
(.right true 176250000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t25438 t25396)
(.right false 70781250000000000000000000
(.left true 591269836425781250000000000
(.stop 95 t25440 t25445)
(.stop 95 t25441 t25445))
(.right true 102812500000000000000000000
(.stop 127 t25439 t25448)
(.stop 127 t25439 t25447))))
(.right false 70781250000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25438 t25442)
(.stop 127 t25439 t25442))
(.left false 984375000000000000000000000
(.stop 95 t25438 t25444)
(.stop 127 t25439 t25444)))))))
(.left false 968750000000000000000000000
(.right false 47187500000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t25449 t25375)
(.stop 95 t25450 t25375))
(.left true 654962158203125000000000000
(.right true 176250000000000000000000000
(.stop 95 t25449 t25396)
(.stop 95 t25449 t25395))
(.stop 95 t25450 t25376)))
(.right false 47187500000000000000000000
(.left true 654962158203125000000000000
(.right false 23593750000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25451 t25435)
(.stop 127 t25452 t25435))
(.left false 984375000000000000000000000
(.stop 95 t25451 t25437)
(.left true 633149719238281250000000000
(.stop 95 t25453 t25437)
(.stop 95 t25454 t25437))))
(.left false 984375000000000000000000000
(.stop 95 t25455 t25375)
(.stop 95 t25456 t25375)))
(.left true 654962158203125000000000000
(.right true 176250000000000000000000000
(.left false 984375000000000000000000000
(.stop 127 t25451 t25396)
(.right false 70781250000000000000000000
(.left true 633149719238281250000000000
(.stop 95 t25453 t25445)
(.stop 95 t25454 t25445))
(.left true 633149719238281250000000000
(.stop 127 t25453 t25446)
(.stop 95 t25454 t25446))))
(.right false 70781250000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25451 t25442)
(.stop 127 t25452 t25442))
(.left false 984375000000000000000000000
(.stop 95 t25451 t25444)
(.stop 127 t25452 t25444))))
(.right true 176250000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25455 t25396)
(.stop 127 t25456 t25396))
(.right false 70781250000000000000000000
(.stop 95 t25457 t25442)
(.stop 95 t25457 t25444))))))))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right true 176250000000000000000000000
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t25428 t25380)
(.stop 95 t25429 t25380))
(.left false 906250000000000000000000000
(.stop 95 t25428 t25381)
(.right true 102812500000000000000000000
(.stop 95 t25429 t25398)
(.stop 95 t25429 t25397))))
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t25428 t25378)
(.stop 95 t25429 t25378))
(.left false 906250000000000000000000000
(.stop 95 t25428 t25379)
(.stop 95 t25429 t25379))))
(.right true 176250000000000000000000000
(.left false 906250000000000000000000000
(.right false 141562500000000000000000000
(.stop 95 t25430 t25380)
(.stop 95 t25430 t25381))
(.right false 141562500000000000000000000
(.stop 127 t25431 t25380)
(.left true 654962158203125000000000000
(.stop 95 t25458 t25381)
(.stop 95 t25459 t25381))))
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t25430 t25378)
(.stop 95 t25431 t25378))
(.left false 906250000000000000000000000
(.stop 95 t25430 t25379)
(.stop 95 t25431 t25379)))))
(.left true 611918945312500000000000000
(.right true 176250000000000000000000000
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.stop 159 t25432 t25380)
(.stop 159 t25433 t25380))
(.left true 571202392578125000000000000
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25434 t25401)
(.stop 127 t25436 t25401))
(.right false 117968750000000000000000000
(.stop 127 t25443 t25463)
(.stop 95 t25443 t25464)))
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25438 t25401)
(.left true 591269836425781250000000000
(.stop 127 t25440 t25401)
(.stop 127 t25441 t25401)))
(.right false 117968750000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25438 t25463)
(.stop 95 t25439 t25463))
(.stop 127 t25462 t25464)))))
(.left false 968750000000000000000000000
(.right true 102812500000000000000000000
(.left true 571202392578125000000000000
(.stop 95 t25432 t25398)
(.stop 95 t25433 t25398))
(.left true 571202392578125000000000000
(.stop 95 t25432 t25397)
(.stop 95 t25433 t25397)))
(.right true 102812500000000000000000000
(.left true 571202392578125000000000000
(.right true 55078125000000000000000000
(.stop 127 t25443 t25468)
(.stop 127 t25443 t25467))
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25438 t25468)
(.stop 127 t25439 t25468))
(.left false 984375000000000000000000000
(.stop 95 t25438 t25467)
(.stop 127 t25439 t25467))))
(.left true 571202392578125000000000000
(.stop 127 t25443 t25397)
(.right false 165156250000000000000000000
(.stop 127 t25462 t25465)
(.stop 127 t25462 t25466))))))
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.stop 95 t25432 t25378)
(.stop 95 t25433 t25378))
(.left true 571202392578125000000000000
(.right false 117968750000000000000000000
(.stop 127 t25443 t25460)
(.stop 95 t25443 t25461))
(.right false 117968750000000000000000000
(.stop 127 t25462 t25460)
(.stop 127 t25462 t25461))))
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.stop 127 t25432 t25379)
(.stop 95 t25433 t25379))
(.left true 571202392578125000000000000
(.stop 127 t25443 t25379)
(.stop 159 t25462 t25379)))))
(.right true 176250000000000000000000000
(.left false 968750000000000000000000000
(.right false 141562500000000000000000000
(.left true 654962158203125000000000000
(.stop 127 t25449 t25380)
(.stop 95 t25450 t25380))
(.left true 654962158203125000000000000
(.right true 102812500000000000000000000
(.stop 95 t25449 t25398)
(.stop 95 t25449 t25397))
(.stop 127 t25450 t25381)))
(.right false 141562500000000000000000000
(.left true 654962158203125000000000000
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25451 t25401)
(.left true 633149719238281250000000000
(.stop 127 t25453 t25401)
(.stop 95 t25454 t25401)))
(.left false 984375000000000000000000000
(.stop 95 t25451 t25400)
(.right false 117968750000000000000000000
(.stop 95 t25452 t25463)
(.stop 95 t25452 t25464))))
(.right true 102812500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25455 t25401)
(.stop 95 t25456 t25401))
(.stop 127 t25457 t25400)))
(.right true 102812500000000000000000000
(.left true 654962158203125000000000000
(.left false 984375000000000000000000000
(.stop 127 t25451 t25398)
(.right true 55078125000000000000000000
(.stop 127 t25452 t25468)
(.stop 127 t25452 t25467)))
(.left false 984375000000000000000000000
(.stop 95 t25455 t25398)
(.stop 127 t25456 t25398)))
(.left true 654962158203125000000000000
(.left false 984375000000000000000000000
(.stop 95 t25451 t25397)
(.stop 127 t25452 t25397))
(.stop 127 t25457 t25397)))))
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t25449 t25378)
(.stop 95 t25450 t25378))
(.left true 654962158203125000000000000
(.right false 117968750000000000000000000
(.stop 127 t25469 t25460)
(.stop 127 t25469 t25461))
(.stop 127 t25457 t25378)))
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t25449 t25379)
(.stop 95 t25450 t25379))
(.left true 654962158203125000000000000
(.stop 159 t25469 t25379)
(.stop 127 t25457 t25379))))))))
(.left false 937500000000000000000000000
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.left false 906250000000000000000000000
(.stop 95 t25470 t25156)
(.stop 95 t25471 t25156))
(.stop 63 t25472 t25156))
(.left true 798051757812500000000000000
(.right false 141562500000000000000000000
(.stop 95 t25473 t25421)
(.left false 906250000000000000000000000
(.stop 95 t25470 t25422)
(.stop 95 t25471 t25422)))
(.stop 63 t25472 t25157)))
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.left false 968750000000000000000000000
(.right false 47187500000000000000000000
(.stop 95 t25474 t25375)
(.stop 95 t25474 t25376))
(.right false 47187500000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t25475 t25375)
(.stop 95 t25476 t25375))
(.left true 748028564453125000000000000
(.stop 95 t25475 t25376)
(.stop 95 t25476 t25376))))
(.stop 95 t25477 t25156))
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.left false 968750000000000000000000000
(.right false 141562500000000000000000000
(.stop 95 t25474 t25380)
(.stop 95 t25474 t25381))
(.right false 141562500000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t25475 t25380)
(.stop 95 t25476 t25380))
(.left true 748028564453125000000000000
(.stop 127 t25475 t25381)
(.stop 95 t25476 t25381))))
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t25474 t25378)
(.stop 127 t25478 t25378))
(.left false 968750000000000000000000000
(.stop 95 t25474 t25379)
(.stop 95 t25478 t25379))))
(.left false 968750000000000000000000000
(.stop 95 t25479 t25157)
(.stop 95 t25480 t25157))))))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 937500000000000000000000000
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t25428 t25314)
(.left true 571202392578125000000000000
(.stop 127 t25483 t25314)
(.stop 95 t25484 t25314)))
(.right false 235937500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t25428 t25407)
(.stop 95 t25429 t25407))
(.stop 159 t25481 t25408)))
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t25430 t25314)
(.left true 654962158203125000000000000
(.stop 95 t25458 t25314)
(.stop 95 t25459 t25314)))
(.right false 235937500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t25430 t25407)
(.stop 95 t25431 t25407))
(.left false 906250000000000000000000000
(.stop 95 t25430 t25408)
(.stop 95 t25431 t25408)))))
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t25428 t25311)
(.stop 127 t25429 t25311))
(.stop 159 t25481 t25312))
(.right false 235937500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t25430 t25311)
(.stop 127 t25431 t25311))
(.stop 191 t25482 t25312))))
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.right true 55078125000000000000000000
(.stop 95 t25432 t25410)
(.stop 127 t25432 t25409))
(.right true 55078125000000000000000000
(.stop 95 t25433 t25410)
(.stop 127 t25433 t25409)))
(.left true 571202392578125000000000000
(.right true 55078125000000000000000000
(.right false 235937500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25434 t25489)
(.stop 95 t25436 t25489))
(.left false 984375000000000000000000000
(.stop 95 t25434 t25490)
(.stop 127 t25436 t25490)))
(.right false 235937500000000000000000000
(.stop 95 t25443 t25411)
(.stop 95 t25443 t25412)))
(.right true 55078125000000000000000000
(.right false 235937500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25438 t25489)
(.stop 127 t25439 t25489))
(.left false 984375000000000000000000000
(.stop 95 t25438 t25490)
(.left true 591269836425781250000000000
(.stop 127 t25440 t25490)
(.stop 127 t25441 t25490))))
(.right false 235937500000000000000000000
(.stop 127 t25462 t25411)
(.stop 127 t25462 t25412)))))
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t25485 t25407)
(.left true 571202392578125000000000000
(.stop 127 t25443 t25407)
(.stop 127 t25462 t25407)))
(.left false 968750000000000000000000000
(.stop 127 t25485 t25408)
(.left true 571202392578125000000000000
(.stop 127 t25443 t25408)
(.stop 127 t25462 t25408)))))
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.right false 235937500000000000000000000
(.stop 95 t25449 t25491)
(.stop 127 t25449 t25492))
(.stop 159 t25450 t25314))
(.left true 654962158203125000000000000
(.right false 235937500000000000000000000
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25451 t25489)
(.left true 633149719238281250000000000
(.stop 95 t25453 t25489)
(.stop 95 t25454 t25489)))
(.stop 127 t25469 t25411))
(.right true 55078125000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25451 t25490)
(.left true 633149719238281250000000000
(.stop 127 t25453 t25490)
(.stop 95 t25454 t25490)))
(.stop 127 t25469 t25412)))
(.right false 235937500000000000000000000
(.right true 55078125000000000000000000
(.stop 127 t25457 t25489)
(.stop 95 t25457 t25411))
(.right true 55078125000000000000000000
(.stop 127 t25457 t25490)
(.stop 95 t25457 t25412)))))
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t25449 t25407)
(.stop 95 t25450 t25407))
(.left true 654962158203125000000000000
(.stop 127 t25469 t25407)
(.stop 127 t25457 t25407)))
(.left false 968750000000000000000000000
(.stop 127 t25487 t25408)
(.left true 654962158203125000000000000
(.stop 127 t25469 t25408)
(.stop 127 t25457 t25408))))))
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t25485 t25311)
(.left true 571202392578125000000000000
(.stop 127 t25443 t25311)
(.stop 127 t25462 t25311)))
(.left false 968750000000000000000000000
(.stop 127 t25485 t25312)
(.stop 159 t25486 t25312)))
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t25487 t25311)
(.left true 654962158203125000000000000
(.stop 127 t25469 t25311)
(.stop 127 t25457 t25311)))
(.left false 968750000000000000000000000
(.stop 127 t25487 t25312)
(.stop 159 t25488 t25312))))))
(.right true 176250000000000000000000000
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 611918945312500000000000000
(.left false 906250000000000000000000000
(.stop 95 t25428 t25318)
(.right true 55078125000000000000000000
(.stop 95 t25429 t25416)
(.stop 95 t25429 t25415)))
(.left false 906250000000000000000000000
(.stop 95 t25430 t25318)
(.left true 654962158203125000000000000
(.stop 127 t25458 t25318)
(.stop 95 t25459 t25318))))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t25481 t25413)
(.stop 127 t25481 t25414))
(.left false 906250000000000000000000000
(.stop 127 t25430 t25317)
(.right false 330312500000000000000000000
(.stop 95 t25431 t25413)
(.stop 95 t25431 t25414)))))
(.right true 102812500000000000000000000
(.left true 611918945312500000000000000
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.left true 571202392578125000000000000
(.stop 95 t25432 t25416)
(.stop 95 t25433 t25416))
(.left true 571202392578125000000000000
(.stop 95 t25432 t25415)
(.stop 95 t25433 t25415)))
(.right true 55078125000000000000000000
(.left true 571202392578125000000000000
(.right false 330312500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25434 t25499)
(.stop 127 t25436 t25499))
(.left false 984375000000000000000000000
(.stop 95 t25434 t25500)
(.stop 127 t25436 t25500)))
(.right false 330312500000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25438 t25499)
(.left true 591269836425781250000000000
(.stop 127 t25440 t25499)
(.stop 127 t25441 t25499)))
(.left false 984375000000000000000000000
(.stop 95 t25438 t25500)
(.right true 28457031250000000000000000
(.stop 127 t25439 t25502)
(.stop 95 t25439 t25501)))))
(.left true 571202392578125000000000000
(.stop 127 t25443 t25415)
(.right false 330312500000000000000000000
(.stop 95 t25462 t25497)
(.stop 95 t25462 t25498)))))
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.right true 55078125000000000000000000
(.stop 95 t25449 t25416)
(.stop 95 t25449 t25415))
(.right true 55078125000000000000000000
(.stop 95 t25450 t25416)
(.stop 95 t25450 t25415)))
(.right true 55078125000000000000000000
(.left true 654962158203125000000000000
(.left false 984375000000000000000000000
(.stop 127 t25451 t25416)
(.right false 330312500000000000000000000
(.left true 633149719238281250000000000
(.stop 127 t25453 t25499)
(.stop 95 t25454 t25499))
(.left true 633149719238281250000000000
(.stop 127 t25453 t25500)
(.stop 127 t25454 t25500))))
(.left false 984375000000000000000000000
(.stop 95 t25455 t25416)
(.right false 330312500000000000000000000
(.stop 95 t25456 t25499)
(.stop 95 t25456 t25500))))
(.left true 654962158203125000000000000
(.right false 330312500000000000000000000
(.stop 95 t25469 t25497)
(.stop 95 t25469 t25498))
(.stop 127 t25457 t25415)))))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t25485 t25413)
(.left true 571202392578125000000000000
(.stop 127 t25443 t25413)
(.stop 127 t25462 t25413)))
(.left false 968750000000000000000000000
(.stop 127 t25485 t25414)
(.stop 159 t25486 t25414)))
(.left false 968750000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t25487 t25413)
(.stop 127 t25487 t25414))
(.right false 330312500000000000000000000
(.left true 654962158203125000000000000
(.stop 127 t25469 t25413)
(.stop 127 t25457 t25413))
(.stop 159 t25488 t25414))))))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 159 t25481 t25403)
(.stop 159 t25481 t25404))
(.right false 330312500000000000000000000
(.stop 159 t25482 t25403)
(.stop 159 t25482 t25404)))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t25485 t25403)
(.stop 127 t25486 t25403))
(.right true 220312500000000000000000000
(.stop 127 t25493 t25495)
(.stop 127 t25493 t25494)))
(.right false 330312500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t25487 t25403)
(.stop 127 t25488 t25403))
(.right true 220312500000000000000000000
(.stop 127 t25496 t25495)
(.stop 127 t25496 t25494)))))))
(.right false 283125000000000000000000000
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t25473 t25314)
(.stop 159 t25473 t25313))
(.right false 235937500000000000000000000
(.stop 95 t25473 t25311)
(.stop 95 t25473 t25312)))
(.stop 127 t25472 t25133))
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t25474 t25314)
(.left true 748028564453125000000000000
(.right false 235937500000000000000000000
(.stop 95 t25475 t25491)
(.stop 95 t25475 t25492))
(.stop 95 t25476 t25314)))
(.left false 968750000000000000000000000
(.stop 127 t25474 t25313)
(.right false 235937500000000000000000000
(.stop 127 t25478 t25407)
(.stop 95 t25478 t25408))))
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t25474 t25311)
(.stop 95 t25478 t25311))
(.left false 968750000000000000000000000
(.stop 95 t25474 t25312)
(.stop 95 t25478 t25312))))
(.right true 176250000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t25479 t25308)
(.stop 95 t25480 t25308))
(.stop 95 t25477 t25307))))
(.left false 937500000000000000000000000
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.right true 102812500000000000000000000
(.stop 127 t25473 t25318)
(.stop 127 t25473 t25317))
(.stop 95 t25472 t25138))
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.stop 95 t25473 t25403)
(.stop 127 t25473 t25404))
(.stop 95 t25472 t25137)))
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t25474 t25318)
(.left true 748028564453125000000000000
(.right true 55078125000000000000000000
(.stop 95 t25475 t25416)
(.stop 95 t25475 t25415))
(.stop 95 t25476 t25318)))
(.left false 968750000000000000000000000
(.stop 127 t25474 t25317)
(.left true 748028564453125000000000000
(.stop 127 t25475 t25317)
(.stop 95 t25476 t25317))))
(.right true 102812500000000000000000000
(.stop 95 t25477 t25318)
(.stop 95 t25477 t25317)))
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.stop 159 t25503 t25403)
(.stop 159 t25503 t25404))
(.stop 95 t25477 t25137))))))))
(.left false 875000000000000000000000000
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t25504 t25129)
(.stop 63 t25505 t25129))
(.left false 812500000000000000000000000
(.stop 63 t25504 t25131)
(.right false 283125000000000000000000000
(.stop 63 t25505 t25133)
(.stop 63 t25505 t25134))))
(.stop 63 t25506 t25228))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t25507 t25129)
(.left true 1021411132812500000000000000
(.stop 63 t25508 t25129)
(.stop 47 t25509 t25129)))
(.left false 937500000000000000000000000
(.right false 283125000000000000000000000
(.stop 95 t25507 t25133)
(.stop 159 t25507 t25134))
(.right false 283125000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t25508 t25133)
(.stop 47 t25509 t25133))
(.left true 1021411132812500000000000000
(.stop 95 t25508 t25134)
(.stop 47 t25509 t25134)))))
(.right false 188750000000000000000000000
(.stop 63 t25510 t25129)
(.left false 937500000000000000000000000
(.stop 47 t25511 t25131)
(.stop 47 t25512 t25131)))))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.right true 176250000000000000000000000
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t25368 t25150)
(.right false 471875000000000000000000000
(.stop 95 t25368 t25261)
(.stop 95 t25368 t25262)))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.stop 127 t25402 t25327)
(.stop 127 t25402 t25328))
(.left false 812500000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t25377 t25327)
(.stop 95 t25377 t25328))
(.right false 471875000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t25373 t25327)
(.stop 95 t25374 t25327))
(.left true 463012695312500000000000000
(.stop 95 t25373 t25328)
(.stop 127 t25374 t25328)))))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.stop 127 t25402 t25261)
(.left false 812500000000000000000000000
(.stop 159 t25377 t25261)
(.left true 463012695312500000000000000
(.stop 95 t25373 t25261)
(.stop 127 t25374 t25261))))
(.left true 402519531250000000000000000
(.stop 127 t25402 t25262)
(.left false 812500000000000000000000000
(.stop 159 t25377 t25262)
(.left true 463012695312500000000000000
(.stop 95 t25373 t25262)
(.stop 127 t25374 t25262)))))))
(.right true 102812500000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t25382 t25150)
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t25383 t25327)
(.stop 95 t25384 t25327))
(.left false 937500000000000000000000000
(.stop 95 t25383 t25328)
(.stop 95 t25384 t25328)))
(.left false 937500000000000000000000000
(.right false 471875000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t25385 t25327)
(.right true 55078125000000000000000000
(.stop 127 t25386 t25520)
(.stop 95 t25386 t25519)))
(.left true 463012695312500000000000000
(.stop 127 t25385 t25328)
(.right true 55078125000000000000000000
(.stop 127 t25386 t25522)
(.stop 95 t25386 t25521))))
(.right false 471875000000000000000000000
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.stop 95 t25389 t25520)
(.stop 95 t25389 t25519))
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t25390 t25520)
(.left true 496749267578125000000000000
(.stop 95 t25391 t25520)
(.stop 127 t25392 t25520)))
(.left false 968750000000000000000000000
(.stop 95 t25390 t25519)
(.stop 95 t25399 t25519))))
(.left true 463012695312500000000000000
(.right true 55078125000000000000000000
(.stop 95 t25389 t25522)
(.stop 95 t25389 t25521))
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t25390 t25522)
(.left true 496749267578125000000000000
(.stop 95 t25391 t25522)
(.stop 127 t25392 t25522)))
(.stop 127 t25406 t25521)))))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t25382 t25261)
(.stop 95 t25382 t25262))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.stop 127 t25405 t25261)
(.left false 937500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t25385 t25261)
(.stop 191 t25386 t25261))
(.left true 463012695312500000000000000
(.stop 127 t25389 t25261)
(.right true 143203125000000000000000000
(.stop 127 t25406 t25518)
(.stop 127 t25406 t25517)))))
(.left true 402519531250000000000000000
(.stop 127 t25405 t25262)
(.left false 937500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t25385 t25262)
(.stop 127 t25386 t25262))
(.left true 463012695312500000000000000
(.stop 127 t25389 t25262)
(.stop 159 t25406 t25262))))))))
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 127 t25368 t25145)
(.right true 220312500000000000000000000
(.stop 127 t25368 t25324)
(.stop 127 t25368 t25323)))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.stop 159 t25402 t25514)
(.stop 159 t25402 t25513))
(.left false 812500000000000000000000000
(.right true 220312500000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t25371 t25514)
(.stop 127 t25372 t25514))
(.left true 463012695312500000000000000
(.stop 127 t25371 t25513)
(.stop 127 t25372 t25513)))
(.right true 220312500000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t25373 t25514)
(.stop 127 t25374 t25514))
(.left true 463012695312500000000000000
(.stop 127 t25373 t25513)
(.stop 127 t25374 t25513)))))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.stop 159 t25402 t25324)
(.stop 159 t25402 t25323))
(.right true 220312500000000000000000000
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t25371 t25324)
(.stop 127 t25372 t25324))
(.left true 463012695312500000000000000
(.stop 127 t25373 t25324)
(.stop 127 t25374 t25324)))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t25371 t25323)
(.stop 127 t25372 t25323))
(.left true 463012695312500000000000000
(.stop 127 t25373 t25323)
(.stop 127 t25374 t25323)))))))
(.right false 471875000000000000000000000
(.left true 309453125000000000000000000
(.stop 127 t25382 t25145)
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.stop 159 t25405 t25514)
(.stop 159 t25405 t25513))
(.left false 937500000000000000000000000
(.right true 220312500000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t25385 t25514)
(.stop 159 t25386 t25514))
(.left true 463012695312500000000000000
(.stop 127 t25385 t25513)
(.stop 127 t25386 t25513)))
(.right true 220312500000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t25389 t25514)
(.stop 159 t25406 t25514))
(.left true 463012695312500000000000000
(.stop 127 t25389 t25513)
(.stop 127 t25406 t25513))))))
(.left true 309453125000000000000000000
(.stop 127 t25382 t25146)
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.stop 159 t25405 t25324)
(.stop 127 t25405 t25323))
(.right true 220312500000000000000000000
(.left false 937500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t25385 t25324)
(.stop 127 t25386 t25324))
(.left true 463012695312500000000000000
(.stop 127 t25389 t25324)
(.stop 127 t25406 t25324)))
(.left false 937500000000000000000000000
(.stop 191 t25515 t25323)
(.stop 159 t25516 t25323))))))))
(.right true 176250000000000000000000000
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t25368 t25176)
(.stop 127 t25368 t25175))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.left false 812500000000000000000000000
(.stop 95 t25369 t25176)
(.stop 127 t25370 t25176))
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t25377 t25523)
(.stop 127 t25377 t25524))
(.right true 55078125000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t25373 t25528)
(.stop 95 t25374 t25528))
(.right false 660625000000000000000000000
(.stop 127 t25525 t25526)
(.stop 95 t25525 t25527)))))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 127 t25402 t25334)
(.stop 127 t25402 t25335))
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.stop 159 t25377 t25334)
(.stop 159 t25377 t25335))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t25373 t25334)
(.stop 127 t25374 t25334))
(.left true 463012695312500000000000000
(.stop 95 t25373 t25335)
(.stop 127 t25374 t25335)))))))
(.right true 102812500000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t25382 t25176)
(.left true 402519531250000000000000000
(.left false 937500000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t25383 t25528)
(.stop 95 t25383 t25531))
(.right true 55078125000000000000000000
(.stop 95 t25384 t25528)
(.stop 95 t25384 t25531)))
(.left false 937500000000000000000000000
(.right true 55078125000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t25385 t25528)
(.right false 660625000000000000000000000
(.stop 127 t25386 t25532)
(.stop 127 t25386 t25533)))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t25385 t25526)
(.stop 95 t25386 t25526))
(.left true 463012695312500000000000000
(.stop 95 t25385 t25527)
(.stop 95 t25386 t25527))))
(.right true 55078125000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t25389 t25528)
(.right false 660625000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t25390 t25532)
(.left true 496749267578125000000000000
(.stop 95 t25391 t25532)
(.stop 127 t25392 t25532)))
(.left false 968750000000000000000000000
(.stop 127 t25390 t25533)
(.left true 496749267578125000000000000
(.stop 95 t25391 t25533)
(.stop 127 t25392 t25533)))))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t25389 t25526)
(.stop 127 t25406 t25526))
(.left true 463012695312500000000000000
(.stop 95 t25389 t25527)
(.stop 95 t25406 t25527)))))))
(.left true 309453125000000000000000000
(.stop 127 t25382 t25175)
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 127 t25405 t25334)
(.stop 127 t25405 t25335))
(.left false 937500000000000000000000000
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t25385 t25334)
(.stop 127 t25386 t25334))
(.left true 463012695312500000000000000
(.stop 127 t25385 t25335)
(.stop 127 t25386 t25335)))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t25389 t25334)
(.stop 127 t25406 t25334))
(.right true 143203125000000000000000000
(.stop 127 t25516 t25530)
(.stop 127 t25516 t25529))))))))
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right true 220312500000000000000000000
(.stop 159 t25368 t25170)
(.right false 660625000000000000000000000
(.stop 127 t25368 t25329)
(.stop 127 t25368 t25330)))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.stop 159 t25402 t25336)
(.stop 159 t25402 t25331))
(.right false 660625000000000000000000000
(.stop 159 t25402 t25329)
(.stop 159 t25402 t25330)))
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.stop 255 t25377 t25336)
(.left true 463012695312500000000000000
(.stop 127 t25373 t25336)
(.stop 127 t25374 t25336)))
(.left false 812500000000000000000000000
(.stop 319 t25377 t25331)
(.left true 463012695312500000000000000
(.stop 127 t25373 t25331)
(.stop 127 t25374 t25331))))
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t25371 t25329)
(.stop 127 t25372 t25329))
(.left true 463012695312500000000000000
(.stop 127 t25373 t25329)
(.stop 127 t25374 t25329)))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t25371 t25330)
(.stop 159 t25372 t25330))
(.left true 463012695312500000000000000
(.stop 127 t25373 t25330)
(.stop 127 t25374 t25330)))))))
(.left true 309453125000000000000000000
(.right true 220312500000000000000000000
(.stop 159 t25382 t25170)
(.stop 159 t25382 t25169))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t25405 t25336)
(.stop 127 t25405 t25331))
(.right false 660625000000000000000000000
(.stop 127 t25405 t25329)
(.stop 127 t25405 t25330)))
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.stop 319 t25515 t25336)
(.stop 191 t25516 t25336))
(.left false 937500000000000000000000000
(.stop 255 t25515 t25331)
(.stop 191 t25516 t25331)))
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.stop 191 t25515 t25329)
(.stop 159 t25516 t25329))
(.left false 937500000000000000000000000
(.stop 191 t25515 t25330)
(.stop 159 t25516 t25330)))))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 875000000000000000000000000
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 471875000000000000000000000
(.stop 95 t25417 t25327)
(.stop 95 t25417 t25328))
(.stop 95 t25418 t25150))
(.left true 611918945312500000000000000
(.right false 471875000000000000000000000
(.stop 95 t25419 t25327)
(.stop 127 t25419 t25328))
(.right false 471875000000000000000000000
(.stop 95 t25420 t25327)
(.stop 95 t25420 t25328))))
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t25417 t25261)
(.stop 95 t25418 t25261))
(.left true 611918945312500000000000000
(.stop 127 t25419 t25261)
(.stop 127 t25420 t25261)))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t25417 t25262)
(.stop 95 t25418 t25262))
(.left true 611918945312500000000000000
(.stop 127 t25419 t25262)
(.stop 127 t25420 t25262)))))
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t25417 t25145)
(.stop 127 t25418 t25145))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t25419 t25514)
(.stop 127 t25419 t25513))
(.right true 220312500000000000000000000
(.stop 127 t25420 t25514)
(.stop 127 t25420 t25513))))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t25417 t25324)
(.stop 127 t25417 t25323))
(.stop 159 t25418 t25146))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t25419 t25324)
(.stop 127 t25419 t25323))
(.right true 220312500000000000000000000
(.stop 127 t25420 t25324)
(.stop 127 t25420 t25323))))))
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t25426 t25150)
(.stop 63 t25427 t25150))
(.left true 798051757812500000000000000
(.stop 127 t25426 t25149)
(.stop 63 t25427 t25149)))
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t25424 t25150)
(.stop 63 t25425 t25150))
(.right false 471875000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t25424 t25261)
(.stop 63 t25425 t25261))
(.left true 798051757812500000000000000
(.stop 95 t25424 t25262)
(.stop 63 t25425 t25262)))))
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t25426 t25145)
(.stop 63 t25427 t25145))
(.left true 798051757812500000000000000
(.stop 127 t25424 t25145)
(.stop 95 t25425 t25145)))
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t25426 t25146)
(.stop 63 t25427 t25146))
(.left true 798051757812500000000000000
(.stop 127 t25424 t25146)
(.stop 95 t25425 t25146))))))
(.right true 176250000000000000000000000
(.left true 700332031250000000000000000
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 471875000000000000000000000
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t25428 t25520)
(.stop 95 t25429 t25520))
(.stop 127 t25481 t25519))
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t25428 t25522)
(.stop 95 t25429 t25522))
(.stop 127 t25481 t25521)))
(.right false 471875000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t25430 t25327)
(.right true 55078125000000000000000000
(.stop 95 t25431 t25520)
(.stop 95 t25431 t25519)))
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t25430 t25522)
(.stop 95 t25431 t25522))
(.stop 127 t25482 t25521))))
(.left true 611918945312500000000000000
(.right false 471875000000000000000000000
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.stop 95 t25432 t25520)
(.stop 95 t25433 t25520))
(.left true 571202392578125000000000000
(.right true 28457031250000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25434 t25537)
(.stop 95 t25436 t25537))
(.stop 95 t25443 t25536))
(.right true 28457031250000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25438 t25537)
(.left true 591269836425781250000000000
(.stop 95 t25440 t25537)
(.stop 127 t25441 t25537)))
(.stop 127 t25462 t25536))))
(.left false 968750000000000000000000000
(.stop 127 t25485 t25519)
(.left true 571202392578125000000000000
(.stop 127 t25443 t25519)
(.stop 127 t25462 t25519))))
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.stop 95 t25432 t25522)
(.stop 127 t25433 t25522))
(.left true 571202392578125000000000000
(.right true 28457031250000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25434 t25539)
(.stop 95 t25436 t25539))
(.stop 95 t25443 t25538))
(.right true 28457031250000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25438 t25539)
(.left true 591269836425781250000000000
(.stop 95 t25440 t25539)
(.stop 127 t25441 t25539)))
(.stop 95 t25462 t25538))))
(.left false 968750000000000000000000000
(.stop 127 t25485 t25521)
(.stop 127 t25486 t25521))))
(.right false 471875000000000000000000000
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t25449 t25520)
(.stop 95 t25450 t25520))
(.stop 127 t25487 t25519))
(.right true 55078125000000000000000000
(.left true 654962158203125000000000000
(.left false 984375000000000000000000000
(.stop 127 t25451 t25520)
(.right true 28457031250000000000000000
(.left true 633149719238281250000000000
(.stop 95 t25453 t25537)
(.stop 95 t25454 t25537))
(.stop 95 t25452 t25536)))
(.left false 984375000000000000000000000
(.stop 95 t25455 t25520)
(.right true 28457031250000000000000000
(.stop 95 t25456 t25537)
(.stop 95 t25456 t25536))))
(.left true 654962158203125000000000000
(.stop 127 t25469 t25519)
(.stop 95 t25457 t25519))))
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t25449 t25522)
(.stop 95 t25450 t25522))
(.left true 654962158203125000000000000
(.right true 28457031250000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25451 t25539)
(.left true 633149719238281250000000000
(.stop 127 t25453 t25539)
(.stop 95 t25454 t25539)))
(.stop 95 t25469 t25538))
(.right true 28457031250000000000000000
(.stop 127 t25457 t25539)
(.stop 95 t25457 t25538))))
(.left false 968750000000000000000000000
(.stop 127 t25487 t25521)
(.left true 654962158203125000000000000
(.stop 95 t25469 t25521)
(.stop 95 t25457 t25521)))))))
(.left false 937500000000000000000000000
(.right false 471875000000000000000000000
(.left true 611918945312500000000000000
(.right true 143203125000000000000000000
(.stop 127 t25481 t25518)
(.stop 127 t25481 t25517))
(.left false 906250000000000000000000000
(.stop 127 t25430 t25261)
(.stop 127 t25431 t25261)))
(.left true 611918945312500000000000000
(.right true 143203125000000000000000000
(.stop 127 t25481 t25535)
(.stop 127 t25481 t25534))
(.left false 906250000000000000000000000
(.stop 127 t25430 t25262)
(.stop 127 t25431 t25262))))
(.right false 471875000000000000000000000
(.left true 611918945312500000000000000
(.right true 143203125000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t25485 t25518)
(.stop 127 t25486 t25518))
(.stop 127 t25493 t25517))
(.left false 968750000000000000000000000
(.right true 143203125000000000000000000
(.stop 127 t25487 t25518)
(.stop 127 t25487 t25517))
(.right true 143203125000000000000000000
(.stop 127 t25488 t25518)
(.stop 127 t25488 t25517))))
(.left true 611918945312500000000000000
(.right true 143203125000000000000000000
(.stop 127 t25493 t25535)
(.stop 127 t25493 t25534))
(.left false 968750000000000000000000000
(.stop 127 t25487 t25262)
(.stop 191 t25488 t25262))))))
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.stop 127 t25473 t25327)
(.left false 906250000000000000000000000
(.stop 95 t25470 t25328)
(.stop 95 t25471 t25328)))
(.stop 95 t25472 t25150))
(.right false 471875000000000000000000000
(.left true 798051757812500000000000000
(.stop 127 t25473 t25261)
(.stop 95 t25472 t25261))
(.left true 798051757812500000000000000
(.stop 127 t25473 t25262)
(.stop 95 t25472 t25262))))
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t25540 t25327)
(.stop 95 t25541 t25327))
(.left true 748028564453125000000000000
(.right true 55078125000000000000000000
(.stop 95 t25475 t25520)
(.stop 95 t25475 t25519))
(.stop 95 t25476 t25327)))
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t25474 t25522)
(.stop 95 t25474 t25521))
(.right true 55078125000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t25475 t25522)
(.stop 95 t25476 t25522))
(.stop 95 t25478 t25521))))
(.right false 471875000000000000000000000
(.stop 95 t25477 t25327)
(.stop 95 t25477 t25328)))
(.right false 471875000000000000000000000
(.left true 798051757812500000000000000
(.left false 968750000000000000000000000
(.stop 127 t25474 t25261)
(.stop 127 t25478 t25261))
(.stop 95 t25477 t25261))
(.left true 798051757812500000000000000
(.left false 968750000000000000000000000
(.stop 127 t25474 t25262)
(.stop 127 t25478 t25262))
(.stop 95 t25477 t25262))))))
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 191 t25481 t25514)
(.stop 159 t25481 t25513))
(.right true 220312500000000000000000000
(.stop 159 t25482 t25514)
(.stop 127 t25482 t25513)))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 319 t25493 t25514)
(.stop 159 t25493 t25513))
(.right true 220312500000000000000000000
(.stop 255 t25496 t25514)
(.stop 159 t25496 t25513))))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t25481 t25324)
(.stop 159 t25481 t25323))
(.right true 220312500000000000000000000
(.stop 127 t25482 t25324)
(.stop 127 t25482 t25323)))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t25493 t25324)
(.stop 159 t25493 t25323))
(.right true 220312500000000000000000000
(.stop 159 t25496 t25324)
(.stop 127 t25496 t25323)))))
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.stop 127 t25473 t25514)
(.stop 127 t25473 t25513))
(.stop 95 t25472 t25145))
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.stop 159 t25503 t25514)
(.stop 127 t25503 t25513))
(.stop 127 t25477 t25145)))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.stop 127 t25473 t25324)
(.stop 127 t25473 t25323))
(.stop 95 t25472 t25146))
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.stop 127 t25503 t25324)
(.stop 127 t25503 t25323))
(.stop 127 t25477 t25146)))))))
(.left false 875000000000000000000000000
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t25417 t25176)
(.stop 95 t25418 t25176))
(.left true 611918945312500000000000000
(.right false 660625000000000000000000000
(.stop 127 t25419 t25523)
(.stop 127 t25419 t25524))
(.right false 660625000000000000000000000
(.stop 95 t25420 t25523)
(.stop 127 t25420 t25524))))
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t25417 t25334)
(.stop 95 t25418 t25334))
(.left true 611918945312500000000000000
(.stop 95 t25417 t25335)
(.stop 95 t25418 t25335)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t25419 t25334)
(.stop 127 t25420 t25334))
(.left true 611918945312500000000000000
(.stop 127 t25419 t25335)
(.stop 127 t25420 t25335)))))
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t25417 t25336)
(.stop 127 t25417 t25329))
(.right true 220312500000000000000000000
(.stop 127 t25418 t25336)
(.stop 127 t25418 t25329)))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t25417 t25331)
(.stop 159 t25417 t25330))
(.right true 220312500000000000000000000
(.stop 127 t25418 t25331)
(.stop 127 t25418 t25330))))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t25419 t25336)
(.stop 159 t25419 t25329))
(.right true 220312500000000000000000000
(.stop 127 t25420 t25336)
(.stop 127 t25420 t25329)))
(.right true 220312500000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t25419 t25331)
(.stop 127 t25420 t25331))
(.left true 611918945312500000000000000
(.stop 159 t25419 t25330)
(.stop 127 t25420 t25330))))))
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t25426 t25176)
(.stop 63 t25427 t25176))
(.left true 798051757812500000000000000
(.stop 95 t25426 t25175)
(.stop 63 t25427 t25175)))
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t25424 t25176)
(.stop 63 t25425 t25176))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t25424 t25334)
(.stop 95 t25424 t25335))
(.stop 95 t25425 t25175))))
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t25426 t25153)
(.stop 127 t25426 t25154))
(.stop 95 t25427 t25143))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 127 t25424 t25153)
(.stop 159 t25424 t25154))
(.stop 159 t25425 t25143)))))
(.right true 176250000000000000000000000
(.left true 700332031250000000000000000
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t25428 t25532)
(.stop 95 t25429 t25532))
(.stop 127 t25481 t25526))
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t25428 t25533)
(.stop 95 t25429 t25533))
(.stop 95 t25481 t25527)))
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t25430 t25532)
(.stop 95 t25431 t25532))
(.stop 127 t25482 t25526))
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t25430 t25533)
(.stop 95 t25431 t25533))
(.stop 95 t25482 t25527))))
(.left true 611918945312500000000000000
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.stop 127 t25432 t25532)
(.stop 127 t25433 t25532))
(.left true 571202392578125000000000000
(.right true 28457031250000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25434 t25545)
(.stop 127 t25436 t25545))
(.stop 95 t25443 t25544))
(.right true 28457031250000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25438 t25545)
(.left true 591269836425781250000000000
(.stop 95 t25440 t25545)
(.stop 127 t25441 t25545)))
(.stop 95 t25462 t25544))))
(.left false 968750000000000000000000000
(.stop 95 t25485 t25526)
(.stop 127 t25486 t25526)))
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.stop 127 t25432 t25533)
(.stop 127 t25433 t25533))
(.left true 571202392578125000000000000
(.right true 28457031250000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25434 t25547)
(.stop 127 t25436 t25547))
(.stop 95 t25443 t25546))
(.right true 28457031250000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25438 t25547)
(.left true 591269836425781250000000000
(.stop 127 t25440 t25547)
(.stop 127 t25441 t25547)))
(.stop 95 t25462 t25546))))
(.left false 968750000000000000000000000
(.stop 95 t25485 t25527)
(.stop 127 t25486 t25527))))
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 127 t25449 t25532)
(.stop 95 t25450 t25532))
(.left true 654962158203125000000000000
(.right true 28457031250000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25451 t25545)
(.left true 633149719238281250000000000
(.stop 127 t25453 t25545)
(.stop 95 t25454 t25545)))
(.stop 95 t25469 t25544))
(.right true 28457031250000000000000000
(.stop 127 t25457 t25545)
(.stop 95 t25457 t25544))))
(.left false 968750000000000000000000000
(.stop 95 t25487 t25526)
(.stop 127 t25488 t25526)))
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 127 t25449 t25533)
(.stop 95 t25450 t25533))
(.left true 654962158203125000000000000
(.right true 28457031250000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25451 t25547)
(.left true 633149719238281250000000000
(.stop 127 t25453 t25547)
(.stop 95 t25454 t25547)))
(.stop 95 t25469 t25546))
(.right true 28457031250000000000000000
(.stop 127 t25457 t25547)
(.stop 95 t25457 t25546))))
(.left false 968750000000000000000000000
(.stop 95 t25487 t25527)
(.stop 95 t25488 t25527))))))
(.left false 937500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t25481 t25334)
(.stop 159 t25482 t25334))
(.left true 611918945312500000000000000
(.stop 159 t25481 t25335)
(.stop 127 t25482 t25335)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.right true 143203125000000000000000000
(.stop 127 t25493 t25543)
(.stop 127 t25493 t25542))
(.right true 143203125000000000000000000
(.stop 127 t25496 t25543)
(.stop 127 t25496 t25542)))
(.left true 611918945312500000000000000
(.right true 143203125000000000000000000
(.stop 95 t25493 t25530)
(.stop 127 t25493 t25529))
(.stop 191 t25496 t25335)))))
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t25470 t25523)
(.stop 95 t25471 t25523))
(.left false 906250000000000000000000000
(.stop 95 t25470 t25524)
(.stop 95 t25471 t25524)))
(.stop 95 t25472 t25176))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 127 t25473 t25334)
(.stop 127 t25473 t25335))
(.stop 95 t25472 t25175)))
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t25474 t25532)
(.stop 95 t25474 t25526))
(.right true 55078125000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t25475 t25532)
(.stop 95 t25476 t25532))
(.stop 95 t25478 t25526)))
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t25474 t25533)
(.stop 95 t25474 t25527))
(.right true 55078125000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t25475 t25533)
(.stop 95 t25476 t25533))
(.stop 95 t25478 t25527))))
(.right false 660625000000000000000000000
(.stop 95 t25477 t25523)
(.stop 127 t25477 t25524)))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t25474 t25334)
(.stop 127 t25478 t25334))
(.stop 127 t25503 t25335))
(.right false 660625000000000000000000000
(.stop 95 t25477 t25334)
(.stop 95 t25477 t25335))))))
(.left true 700332031250000000000000000
(.right true 220312500000000000000000000
(.left false 937500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t25481 t25336)
(.stop 127 t25482 t25336))
(.left true 611918945312500000000000000
(.stop 159 t25481 t25331)
(.stop 127 t25482 t25331)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t25493 t25336)
(.stop 159 t25496 t25336))
(.left true 611918945312500000000000000
(.stop 159 t25493 t25331)
(.stop 127 t25496 t25331))))
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t25481 t25329)
(.stop 127 t25482 t25329))
(.left true 611918945312500000000000000
(.stop 127 t25493 t25329)
(.stop 127 t25496 t25329)))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t25481 t25330)
(.stop 127 t25482 t25330))
(.left true 611918945312500000000000000
(.stop 127 t25493 t25330)
(.stop 127 t25496 t25330)))))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t25473 t25336)
(.stop 127 t25473 t25329))
(.right true 220312500000000000000000000
(.stop 127 t25473 t25331)
(.stop 127 t25473 t25330)))
(.right false 660625000000000000000000000
(.stop 95 t25472 t25153)
(.stop 95 t25472 t25154)))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t25503 t25336)
(.stop 127 t25503 t25329))
(.right true 220312500000000000000000000
(.stop 127 t25503 t25331)
(.stop 127 t25503 t25330)))
(.right false 660625000000000000000000000
(.stop 127 t25477 t25153)
(.stop 127 t25477 t25154))))))))
(.left false 875000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 812500000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t25504 t25141)
(.stop 63 t25504 t25140))
(.right true 176250000000000000000000000
(.stop 95 t25505 t25141)
(.stop 95 t25505 t25140)))
(.stop 47 t25506 t25139))
(.left true 1147050781250000000000000000
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.stop 63 t25504 t25144)
(.stop 95 t25505 t25144))
(.left false 812500000000000000000000000
(.stop 63 t25504 t25143)
(.stop 95 t25505 t25143)))
(.stop 47 t25506 t25142)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 937500000000000000000000000
(.right true 176250000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t25548 t25141)
(.stop 47 t25549 t25141))
(.right false 471875000000000000000000000
(.stop 95 t25507 t25145)
(.stop 95 t25507 t25146)))
(.right true 176250000000000000000000000
(.left true 1021411132812500000000000000
(.right true 102812500000000000000000000
(.stop 63 t25508 t25150)
(.stop 95 t25508 t25149))
(.stop 63 t25509 t25141))
(.right false 471875000000000000000000000
(.stop 95 t25550 t25145)
(.stop 95 t25550 t25146))))
(.left false 937500000000000000000000000
(.stop 47 t25511 t25139)
(.stop 63 t25512 t25139)))
(.left true 1147050781250000000000000000
(.right true 176250000000000000000000000
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t25548 t25144)
(.stop 63 t25549 t25144))
(.left true 1021411132812500000000000000
(.right true 102812500000000000000000000
(.stop 95 t25508 t25176)
(.stop 95 t25508 t25175))
(.stop 63 t25509 t25144)))
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t25548 t25143)
(.stop 47 t25549 t25143))
(.left true 1021411132812500000000000000
(.stop 95 t25508 t25143)
(.stop 63 t25509 t25143))))
(.left false 937500000000000000000000000
(.stop 47 t25511 t25142)
(.stop 63 t25512 t25142)))))))))
(.left false 750000000000000000000000000
(.left true 2915312500000000000000000000
(.left true 2096328125000000000000000000
(.left false 625000000000000000000000000
(.right false 377500000000000000000000000
(.stop 31 t25551 t25228)
(.stop 31 t25551 t25285))
(.right false 377500000000000000000000000
(.stop 31 t25552 t25228)
(.left true 1742675781250000000000000000
(.stop 31 t25553 t25285)
(.stop 23 t25554 t25285))))
(.left false 625000000000000000000000000
(.stop 23 t25555 t25287)
(.stop 23 t25556 t25287)))
(.left true 3883203125000000000000000000
(.left false 625000000000000000000000000
(.stop 15 t25557 t25287)
(.stop 15 t25558 t25287))
(.left false 625000000000000000000000000
(.stop 15 t25559 t25287)
(.stop 15 t25560 t25287))))
(.left true 2915312500000000000000000000
(.left false 875000000000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.stop 31 t25561 t25228)
(.stop 23 t25562 t25228))
(.left true 1742675781250000000000000000
(.stop 47 t25561 t25285)
(.stop 23 t25562 t25285)))
(.right false 377500000000000000000000000
(.stop 23 t25563 t25228)
(.stop 23 t25563 t25285)))
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.stop 47 t25564 t25228)
(.stop 23 t25565 t25228))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.stop 47 t25564 t25139)
(.stop 47 t25564 t25142))
(.stop 31 t25565 t25285)))
(.right false 377500000000000000000000000
(.stop 31 t25566 t25228)
(.stop 47 t25566 t25285))))
(.left false 875000000000000000000000000
(.left true 3883203125000000000000000000
(.stop 23 t25567 t25287)
(.stop 15 t25568 t25287))
(.left true 3883203125000000000000000000
(.left true 3380644531250000000000000000
(.stop 15 t25569 t25287)
(.stop 15 t25570 t25287))
(.left true 4422988281250000000000000000
(.stop 15 t25571 t25287)
(.stop 11 t25572 t25287))))))))

theorem tree01_ok : Route.test 92 359 61130661128479 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1426250000000000000000000000
(.left false 250000000000000000000000000
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t25218 t25184)
(.left true 309453125000000000000000000
(.stop 63 t25219 t25184)
(.stop 63 t25220 t25184)))
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t25221 t25185)
(.stop 63 t25221 t25186))
(.right false 283125000000000000000000000
(.stop 47 t25222 t25185)
(.stop 63 t25222 t25186)))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t25219 t25185)
(.stop 95 t25219 t25186))
(.right false 283125000000000000000000000
(.stop 63 t25220 t25185)
(.left true 402519531250000000000000000
(.stop 63 t25223 t25186)
(.stop 47 t25224 t25186))))))
(.left true 905078125000000000000000000
(.left false 125000000000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t25225 t25184)
(.stop 47 t25225 t25573))
(.right false 188750000000000000000000000
(.stop 47 t25226 t25184)
(.stop 63 t25226 t25573)))
(.left false 125000000000000000000000000
(.stop 31 t25227 t25574)
(.stop 31 t25229 t25574))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t25221 t25193)
(.stop 95 t25221 t25194))
(.right false 471875000000000000000000000
(.stop 95 t25222 t25193)
(.left true 402519531250000000000000000
(.stop 63 t25230 t25194)
(.stop 63 t25231 t25194))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 127 t25219 t25193)
(.left false 187500000000000000000000000
(.stop 95 t25234 t25194)
(.stop 95 t25235 t25194)))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.stop 95 t25223 t25193)
(.left false 187500000000000000000000000
(.stop 63 t25236 t25194)
(.stop 95 t25237 t25194)))
(.right false 471875000000000000000000000
(.stop 63 t25224 t25193)
(.stop 63 t25224 t25194)))))
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t25221 t25201)
(.stop 95 t25221 t25202))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 63 t25230 t25201)
(.stop 95 t25230 t25202))
(.stop 95 t25231 t25217)))
(.left true 309453125000000000000000000
(.left false 187500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t25234 t25201)
(.stop 95 t25234 t25202))
(.right false 660625000000000000000000000
(.stop 95 t25235 t25201)
(.stop 95 t25235 t25202)))
(.left true 402519531250000000000000000
(.left false 187500000000000000000000000
(.right false 660625000000000000000000000
(.stop 63 t25236 t25201)
(.stop 95 t25236 t25202))
(.right false 660625000000000000000000000
(.stop 95 t25237 t25201)
(.stop 95 t25237 t25202)))
(.left false 187500000000000000000000000
(.stop 95 t25238 t25217)
(.right false 660625000000000000000000000
(.stop 63 t25239 t25201)
(.stop 63 t25239 t25202)))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t25225 t25575)
(.left true 700332031250000000000000000
(.stop 63 t25240 t25575)
(.stop 47 t25241 t25575)))
(.left false 125000000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t25242 t25217)
(.stop 47 t25243 t25217))
(.left true 700332031250000000000000000
(.stop 95 t25240 t25217)
(.stop 47 t25241 t25217))))
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.stop 31 t25227 t25575)
(.stop 47 t25229 t25575))
(.left false 125000000000000000000000000
(.stop 47 t25227 t25217)
(.stop 47 t25229 t25217))))))
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.left true 309453125000000000000000000
(.stop 127 t25246 t25184)
(.left true 402519531250000000000000000
(.stop 63 t25248 t25184)
(.stop 63 t25249 t25184)))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.stop 95 t25246 t25185)
(.left false 312500000000000000000000000
(.stop 95 t25263 t25186)
(.stop 95 t25264 t25186)))
(.right false 283125000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t25248 t25185)
(.stop 63 t25249 t25185))
(.left true 402519531250000000000000000
(.left false 312500000000000000000000000
(.stop 63 t25255 t25186)
(.stop 95 t25256 t25186))
(.stop 95 t25249 t25186)))))
(.right false 188750000000000000000000000
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t25250 t25187)
(.stop 95 t25250 t25188))
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.stop 63 t25251 t25187)
(.stop 63 t25252 t25187))
(.left true 402519531250000000000000000
(.stop 95 t25251 t25188)
(.stop 63 t25252 t25188))))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.right false 235937500000000000000000000
(.stop 95 t25250 t25189)
(.stop 95 t25250 t25190))
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.stop 95 t25259 t25185)
(.stop 95 t25260 t25185))
(.stop 95 t25252 t25185)))
(.left true 309453125000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t25266 t25186)
(.stop 127 t25267 t25186))
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.stop 95 t25259 t25186)
(.stop 127 t25260 t25186))
(.left false 437500000000000000000000000
(.stop 95 t25253 t25186)
(.stop 95 t25254 t25186)))))))
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.stop 95 t25270 t25184)
(.left true 700332031250000000000000000
(.stop 63 t25271 t25573)
(.stop 47 t25272 t25573)))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.stop 63 t25273 t25184)
(.stop 47 t25274 t25184))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.stop 63 t25273 t25185)
(.stop 95 t25273 t25186))
(.stop 47 t25274 t25573))))
(.left false 375000000000000000000000000
(.stop 47 t25277 t25574)
(.left true 1147050781250000000000000000
(.stop 47 t25278 t25574)
(.stop 31 t25279 t25574)))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 375000000000000000000000000
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t25263 t25193)
(.stop 95 t25264 t25193))
(.left false 312500000000000000000000000
(.stop 95 t25263 t25194)
(.stop 127 t25264 t25194)))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t25255 t25193)
(.stop 95 t25256 t25193))
(.left false 312500000000000000000000000
(.stop 95 t25255 t25194)
(.stop 95 t25256 t25194)))
(.right false 471875000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t25257 t25193)
(.stop 63 t25258 t25193))
(.left false 312500000000000000000000000
(.stop 63 t25257 t25194)
(.stop 95 t25258 t25194)))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t25266 t25193)
(.stop 159 t25267 t25193))
(.left false 437500000000000000000000000
(.stop 127 t25266 t25194)
(.stop 159 t25267 t25194)))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.stop 95 t25259 t25193)
(.stop 127 t25260 t25193))
(.left false 437500000000000000000000000
(.stop 95 t25253 t25193)
(.stop 95 t25254 t25193)))
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.stop 127 t25259 t25194)
(.stop 127 t25260 t25194))
(.left false 437500000000000000000000000
(.stop 95 t25253 t25194)
(.stop 127 t25254 t25194))))))
(.left false 375000000000000000000000000
(.left true 309453125000000000000000000
(.left false 312500000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t25263 t25201)
(.stop 127 t25263 t25202))
(.right false 660625000000000000000000000
(.stop 127 t25264 t25201)
(.stop 127 t25264 t25202)))
(.left false 312500000000000000000000000
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 95 t25255 t25201)
(.stop 95 t25255 t25202))
(.right false 660625000000000000000000000
(.stop 95 t25257 t25201)
(.stop 95 t25257 t25202)))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 95 t25256 t25201)
(.stop 127 t25256 t25202))
(.right false 660625000000000000000000000
(.stop 95 t25258 t25201)
(.stop 95 t25258 t25202)))))
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.left false 437500000000000000000000000
(.stop 159 t25266 t25201)
(.stop 159 t25267 t25201))
(.left false 437500000000000000000000000
(.stop 159 t25266 t25202)
(.stop 159 t25267 t25202)))
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t25259 t25201)
(.stop 159 t25259 t25202))
(.right false 660625000000000000000000000
(.stop 159 t25260 t25201)
(.stop 191 t25260 t25202)))
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t25253 t25201)
(.stop 127 t25253 t25202))
(.right false 660625000000000000000000000
(.stop 159 t25254 t25201)
(.stop 255 t25254 t25202)))))))
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.stop 63 t25280 t25575)
(.stop 63 t25281 t25575))
(.stop 47 t25272 t25575))
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.stop 63 t25280 t25217)
(.stop 95 t25281 t25217))
(.stop 63 t25272 t25217)))
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t25275 t25193)
(.stop 63 t25276 t25193))
(.left false 437500000000000000000000000
(.stop 63 t25275 t25194)
(.stop 95 t25276 t25194)))
(.left false 437500000000000000000000000
(.stop 47 t25282 t25575)
(.stop 63 t25283 t25575)))
(.left true 700332031250000000000000000
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.stop 63 t25275 t25201)
(.stop 95 t25275 t25202))
(.right false 660625000000000000000000000
(.stop 95 t25276 t25201)
(.stop 95 t25276 t25202)))
(.left false 437500000000000000000000000
(.stop 63 t25282 t25217)
(.stop 63 t25283 t25217)))))
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.stop 47 t25277 t25575)
(.stop 47 t25277 t25217))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t25278 t25575)
(.stop 31 t25279 t25575))
(.left true 1147050781250000000000000000
(.stop 47 t25278 t25217)
(.stop 31 t25279 t25217))))))))
(.left true 2915312500000000000000000000
(.left false 250000000000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.stop 31 t25284 t25574)
(.stop 31 t25284 t25576))
(.stop 23 t25286 t25577))
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.stop 47 t25288 t25574)
(.left false 375000000000000000000000000
(.stop 31 t25289 t25576)
(.stop 31 t25290 t25576)))
(.right false 377500000000000000000000000
(.stop 23 t25291 t25574)
(.stop 23 t25291 t25576))))
(.left false 250000000000000000000000000
(.left true 3883203125000000000000000000
(.stop 23 t25292 t25577)
(.stop 15 t25293 t25577))
(.left true 3883203125000000000000000000
(.stop 23 t25294 t25577)
(.stop 15 t25295 t25577)))))
(.left true 1426250000000000000000000000
(.left false 750000000000000000000000000
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.stop 95 t25296 t25187)
(.right false 141562500000000000000000000
(.stop 95 t25296 t25203)
(.stop 95 t25296 t25204)))
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t25297 t25187)
(.stop 95 t25298 t25187))
(.left true 402519531250000000000000000
(.left false 562500000000000000000000000
(.stop 95 t25319 t25188)
(.stop 95 t25320 t25188))
(.left false 562500000000000000000000000
(.stop 63 t25309 t25188)
(.stop 95 t25310 t25188)))))
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.stop 159 t25299 t25187)
(.right false 141562500000000000000000000
(.stop 95 t25299 t25203)
(.left false 687500000000000000000000000
(.stop 95 t25578 t25204)
(.stop 95 t25579 t25204))))
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.left false 687500000000000000000000000
(.stop 95 t25303 t25187)
(.stop 95 t25304 t25187))
(.left false 687500000000000000000000000
(.stop 63 t25301 t25187)
(.stop 95 t25302 t25187)))
(.left true 402519531250000000000000000
(.right false 141562500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t25303 t25203)
(.stop 95 t25304 t25203))
(.left false 687500000000000000000000000
(.stop 95 t25303 t25204)
(.stop 95 t25304 t25204)))
(.left false 687500000000000000000000000
(.stop 95 t25301 t25188)
(.right false 141562500000000000000000000
(.stop 95 t25302 t25203)
(.stop 95 t25302 t25204)))))))
(.left false 625000000000000000000000000
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.right false 235937500000000000000000000
(.stop 127 t25296 t25189)
(.stop 159 t25296 t25190))
(.left true 402519531250000000000000000
(.right false 235937500000000000000000000
(.stop 191 t25297 t25189)
(.left false 562500000000000000000000000
(.stop 95 t25319 t25190)
(.stop 95 t25320 t25190)))
(.left false 562500000000000000000000000
(.stop 95 t25309 t25185)
(.stop 127 t25310 t25185))))
(.left true 309453125000000000000000000
(.right false 330312500000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t25580 t25191)
(.stop 127 t25581 t25191))
(.left false 562500000000000000000000000
(.stop 127 t25580 t25192)
(.stop 127 t25581 t25192)))
(.left true 402519531250000000000000000
(.left false 562500000000000000000000000
(.stop 127 t25319 t25186)
(.right false 330312500000000000000000000
(.stop 95 t25320 t25191)
(.stop 127 t25320 t25192)))
(.left false 562500000000000000000000000
(.stop 127 t25309 t25186)
(.stop 191 t25310 t25186)))))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.right false 235937500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t25578 t25189)
(.stop 127 t25579 t25189))
(.left false 687500000000000000000000000
(.stop 127 t25578 t25190)
(.stop 127 t25579 t25190)))
(.left true 402519531250000000000000000
(.right false 235937500000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t25303 t25189)
(.stop 127 t25304 t25189))
(.left false 687500000000000000000000000
(.stop 127 t25303 t25190)
(.stop 127 t25304 t25190)))
(.left false 687500000000000000000000000
(.right false 235937500000000000000000000
(.stop 95 t25301 t25189)
(.stop 95 t25301 t25190))
(.right false 235937500000000000000000000
(.stop 127 t25302 t25189)
(.stop 159 t25302 t25190)))))
(.left true 309453125000000000000000000
(.right false 330312500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t25578 t25191)
(.stop 127 t25579 t25191))
(.left false 687500000000000000000000000
(.stop 127 t25578 t25192)
(.stop 159 t25579 t25192)))
(.left true 402519531250000000000000000
(.right false 330312500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t25303 t25191)
(.stop 127 t25304 t25191))
(.left false 687500000000000000000000000
(.stop 127 t25303 t25192)
(.stop 159 t25304 t25192)))
(.left false 687500000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t25301 t25191)
(.stop 127 t25301 t25192))
(.right false 330312500000000000000000000
(.stop 159 t25302 t25191)
(.stop 159 t25302 t25192))))))))
(.left true 905078125000000000000000000
(.left false 625000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.stop 63 t25582 t25187)
(.stop 95 t25582 t25188))
(.stop 63 t25339 t25184))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t25337 t25185)
(.stop 95 t25338 t25185))
(.left false 562500000000000000000000000
(.stop 95 t25337 t25186)
(.stop 95 t25338 t25186)))
(.right false 283125000000000000000000000
(.stop 63 t25339 t25185)
(.stop 95 t25339 t25186))))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t25342 t25187)
(.stop 95 t25343 t25187))
(.left false 687500000000000000000000000
(.stop 95 t25342 t25188)
(.left true 611918945312500000000000000
(.stop 95 t25344 t25188)
(.stop 63 t25345 t25188))))
(.left false 687500000000000000000000000
(.stop 63 t25346 t25184)
(.right false 94375000000000000000000000
(.stop 63 t25347 t25187)
(.stop 63 t25347 t25188))))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t25342 t25185)
(.left true 611918945312500000000000000
(.stop 95 t25344 t25185)
(.stop 95 t25345 t25185)))
(.left false 687500000000000000000000000
(.stop 127 t25342 t25186)
(.left true 611918945312500000000000000
(.stop 127 t25344 t25186)
(.stop 95 t25345 t25186))))
(.right false 283125000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t25346 t25185)
(.stop 95 t25347 t25185))
(.left false 687500000000000000000000000
(.stop 63 t25346 t25186)
(.stop 95 t25347 t25186))))))
(.left false 625000000000000000000000000
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.stop 47 t25350 t25184)
(.stop 47 t25350 t25573))
(.stop 31 t25351 t25574))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.stop 47 t25352 t25184)
(.stop 63 t25352 t25573))
(.stop 47 t25353 t25574)))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.left false 562500000000000000000000000
(.stop 255 t25580 t25193)
(.right false 424687500000000000000000000
(.stop 127 t25581 t25209)
(.stop 127 t25581 t25210)))
(.left false 562500000000000000000000000
(.stop 159 t25580 t25194)
(.stop 191 t25581 t25194)))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.left false 562500000000000000000000000
(.stop 159 t25319 t25193)
(.stop 255 t25320 t25193))
(.left false 562500000000000000000000000
(.stop 127 t25309 t25193)
(.left true 463012695312500000000000000
(.stop 127 t25321 t25193)
(.stop 95 t25322 t25193))))
(.left true 402519531250000000000000000
(.left false 562500000000000000000000000
(.stop 159 t25319 t25194)
(.stop 191 t25320 t25194))
(.left false 562500000000000000000000000
(.stop 127 t25309 t25194)
(.stop 159 t25310 t25194)))))
(.right false 471875000000000000000000000
(.left true 309453125000000000000000000
(.right false 424687500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t25578 t25209)
(.stop 159 t25579 t25209))
(.stop 255 t25299 t25210))
(.left true 402519531250000000000000000
(.left false 687500000000000000000000000
(.right false 424687500000000000000000000
(.stop 127 t25303 t25209)
(.stop 127 t25303 t25210))
(.right false 424687500000000000000000000
(.stop 127 t25304 t25209)
(.stop 159 t25304 t25210)))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t25325 t25193)
(.stop 127 t25326 t25193))
(.left true 463012695312500000000000000
(.stop 159 t25315 t25193)
(.stop 127 t25316 t25193)))))
(.left true 309453125000000000000000000
(.left false 687500000000000000000000000
(.stop 191 t25578 t25194)
(.stop 191 t25579 t25194))
(.left true 402519531250000000000000000
(.left false 687500000000000000000000000
(.stop 191 t25303 t25194)
(.stop 191 t25304 t25194))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t25325 t25194)
(.stop 127 t25326 t25194))
(.left true 463012695312500000000000000
(.stop 127 t25315 t25194)
(.stop 127 t25316 t25194)))))))
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t25580 t25201)
(.stop 159 t25581 t25201))
(.left false 562500000000000000000000000
(.stop 159 t25580 t25202)
(.stop 159 t25581 t25202)))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left false 562500000000000000000000000
(.stop 191 t25319 t25201)
(.stop 191 t25320 t25201))
(.left false 562500000000000000000000000
(.stop 255 t25319 t25202)
(.stop 191 t25320 t25202)))
(.right false 660625000000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t25309 t25201)
(.left true 463012695312500000000000000
(.stop 127 t25321 t25201)
(.stop 127 t25322 t25201)))
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t25332 t25202)
(.stop 95 t25333 t25202))
(.left true 463012695312500000000000000
(.stop 127 t25321 t25202)
(.stop 127 t25322 t25202))))))
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.stop 255 t25299 t25201)
(.stop 159 t25299 t25202))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.stop 191 t25303 t25201)
(.stop 159 t25304 t25201))
(.left false 687500000000000000000000000
(.stop 159 t25303 t25202)
(.stop 159 t25304 t25202)))
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t25325 t25201)
(.stop 127 t25326 t25201))
(.left true 463012695312500000000000000
(.stop 127 t25315 t25201)
(.stop 127 t25316 t25201)))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t25325 t25202)
(.stop 127 t25326 t25202))
(.left true 463012695312500000000000000
(.stop 127 t25315 t25202)
(.stop 159 t25316 t25202))))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 625000000000000000000000000
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t25337 t25193)
(.stop 95 t25338 t25193))
(.left false 562500000000000000000000000
(.stop 95 t25337 t25194)
(.stop 127 t25338 t25194)))
(.left false 562500000000000000000000000
(.stop 95 t25340 t25575)
(.right false 471875000000000000000000000
(.stop 63 t25341 t25193)
(.stop 63 t25341 t25194))))
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t25342 t25193)
(.left true 611918945312500000000000000
(.stop 127 t25344 t25193)
(.stop 95 t25345 t25193)))
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t25362 t25194)
(.stop 95 t25363 t25194))
(.left true 611918945312500000000000000
(.stop 127 t25344 t25194)
(.stop 95 t25345 t25194))))
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t25346 t25193)
(.stop 95 t25347 t25193))
(.left false 687500000000000000000000000
(.stop 95 t25346 t25194)
(.stop 127 t25347 t25194)))))
(.left false 625000000000000000000000000
(.left true 700332031250000000000000000
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t25337 t25201)
(.left true 611918945312500000000000000
(.stop 95 t25358 t25202)
(.stop 95 t25359 t25202)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t25354 t25201)
(.stop 95 t25355 t25201))
(.left true 611918945312500000000000000
(.stop 95 t25354 t25202)
(.stop 95 t25355 t25202))))
(.left false 562500000000000000000000000
(.stop 127 t25340 t25217)
(.right false 660625000000000000000000000
(.stop 95 t25341 t25201)
(.stop 95 t25341 t25202))))
(.left true 700332031250000000000000000
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t25362 t25201)
(.stop 95 t25363 t25201))
(.left true 611918945312500000000000000
(.stop 127 t25344 t25201)
(.stop 127 t25345 t25201)))
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t25362 t25202)
(.stop 95 t25363 t25202))
(.left true 611918945312500000000000000
(.stop 159 t25344 t25202)
(.stop 127 t25345 t25202))))
(.left false 687500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t25346 t25201)
(.stop 127 t25346 t25202))
(.right false 660625000000000000000000000
(.stop 159 t25347 t25201)
(.left true 798051757812500000000000000
(.stop 95 t25348 t25202)
(.stop 63 t25349 t25202)))))))
(.left false 625000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t25350 t25575)
(.stop 31 t25351 t25575))
(.left true 1147050781250000000000000000
(.stop 63 t25350 t25217)
(.stop 31 t25351 t25217)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 95 t25352 t25575)
(.stop 47 t25353 t25575))
(.left true 1147050781250000000000000000
(.stop 127 t25352 t25217)
(.stop 47 t25353 t25217)))))))
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 875000000000000000000000000
(.right false 94375000000000000000000000
(.left true 309453125000000000000000000
(.right false 47187500000000000000000000
(.stop 95 t25368 t25583)
(.left false 812500000000000000000000000
(.stop 95 t25584 t25585)
(.stop 95 t25586 t25585)))
(.left true 402519531250000000000000000
(.left false 812500000000000000000000000
(.stop 127 t25369 t25187)
(.right false 47187500000000000000000000
(.stop 95 t25370 t25583)
(.stop 95 t25370 t25585)))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t25371 t25187)
(.stop 95 t25372 t25187))
(.left true 463012695312500000000000000
(.right false 47187500000000000000000000
(.stop 95 t25373 t25583)
(.stop 95 t25373 t25585))
(.right false 47187500000000000000000000
(.stop 95 t25374 t25583)
(.stop 95 t25374 t25585))))))
(.left true 309453125000000000000000000
(.right false 141562500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t25584 t25203)
(.stop 95 t25586 t25203))
(.left false 812500000000000000000000000
(.stop 95 t25584 t25204)
(.stop 127 t25586 t25204)))
(.left true 402519531250000000000000000
(.right false 141562500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t25369 t25203)
(.left true 351333007812500000000000000
(.stop 95 t25587 t25203)
(.stop 95 t25588 t25203)))
(.left false 812500000000000000000000000
(.stop 127 t25369 t25204)
(.left true 351333007812500000000000000
(.stop 127 t25587 t25204)
(.stop 127 t25588 t25204))))
(.left false 812500000000000000000000000
(.right false 141562500000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t25371 t25203)
(.stop 95 t25372 t25203))
(.left true 463012695312500000000000000
(.stop 95 t25371 t25204)
(.stop 95 t25372 t25204)))
(.right false 141562500000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t25373 t25203)
(.stop 95 t25374 t25203))
(.left true 463012695312500000000000000
(.stop 127 t25373 t25204)
(.stop 95 t25374 t25204)))))))
(.right false 94375000000000000000000000
(.left true 309453125000000000000000000
(.left false 937500000000000000000000000
(.right false 47187500000000000000000000
(.stop 95 t25589 t25583)
(.stop 95 t25589 t25585))
(.right false 47187500000000000000000000
(.stop 95 t25590 t25583)
(.stop 95 t25590 t25585)))
(.left true 402519531250000000000000000
(.left false 937500000000000000000000000
(.right false 47187500000000000000000000
(.stop 95 t25383 t25583)
(.left true 351333007812500000000000000
(.stop 95 t25591 t25585)
(.stop 95 t25592 t25585)))
(.right false 47187500000000000000000000
(.left true 351333007812500000000000000
(.stop 95 t25593 t25583)
(.stop 95 t25594 t25583))
(.left true 351333007812500000000000000
(.stop 95 t25593 t25585)
(.left false 968750000000000000000000000
(.stop 95 t25595 t25585)
(.stop 127 t25596 t25585)))))
(.left false 937500000000000000000000000
(.right false 47187500000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t25385 t25583)
(.left false 906250000000000000000000000
(.stop 95 t25387 t25583)
(.stop 95 t25388 t25583)))
(.left true 463012695312500000000000000
(.stop 127 t25385 t25585)
(.left false 906250000000000000000000000
(.stop 95 t25387 t25585)
(.stop 95 t25388 t25585))))
(.right false 47187500000000000000000000
(.left true 463012695312500000000000000
(.left false 968750000000000000000000000
(.stop 95 t25597 t25583)
(.stop 95 t25598 t25583))
(.left false 968750000000000000000000000
(.left true 496749267578125000000000000
(.stop 95 t25393 t25583)
(.stop 95 t25394 t25583))
(.left true 496749267578125000000000000
(.stop 95 t25391 t25583)
(.right true 247500000000000000000000000
(.stop 95 t25392 t25599)
(.stop 95 t25392 t25600)))))
(.left true 463012695312500000000000000
(.left false 968750000000000000000000000
(.stop 95 t25597 t25585)
(.right true 247500000000000000000000000
(.stop 95 t25598 t25601)
(.stop 95 t25598 t25602)))
(.left false 968750000000000000000000000
(.left true 496749267578125000000000000
(.stop 95 t25393 t25585)
(.stop 127 t25394 t25585))
(.left true 496749267578125000000000000
(.stop 95 t25391 t25585)
(.right true 247500000000000000000000000
(.stop 95 t25392 t25601)
(.stop 95 t25392 t25602)))))))))
(.left true 309453125000000000000000000
(.right false 141562500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t25589 t25203)
(.stop 95 t25590 t25203))
(.left false 937500000000000000000000000
(.stop 127 t25589 t25204)
(.stop 127 t25590 t25204)))
(.left true 402519531250000000000000000
(.right false 141562500000000000000000000
(.left false 937500000000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t25591 t25203)
(.right false 117968750000000000000000000
(.stop 95 t25592 t25603)
(.stop 127 t25592 t25604)))
(.left true 351333007812500000000000000
(.stop 127 t25593 t25203)
(.left false 968750000000000000000000000
(.stop 127 t25595 t25203)
(.right false 117968750000000000000000000
(.stop 95 t25596 t25603)
(.stop 127 t25596 t25604)))))
(.left false 937500000000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t25591 t25204)
(.right false 165156250000000000000000000
(.stop 127 t25592 t25605)
(.stop 127 t25592 t25606)))
(.left true 351333007812500000000000000
(.right false 165156250000000000000000000
(.stop 127 t25593 t25605)
(.stop 127 t25593 t25606))
(.right false 165156250000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t25595 t25605)
(.stop 127 t25596 t25605))
(.left false 968750000000000000000000000
(.stop 127 t25595 t25606)
(.stop 127 t25596 t25606))))))
(.left false 937500000000000000000000000
(.right false 141562500000000000000000000
(.left true 463012695312500000000000000
(.left false 906250000000000000000000000
(.stop 95 t25607 t25203)
(.stop 127 t25608 t25203))
(.left false 906250000000000000000000000
(.stop 95 t25387 t25203)
(.stop 127 t25388 t25203)))
(.left true 463012695312500000000000000
(.left false 906250000000000000000000000
(.stop 127 t25607 t25204)
(.stop 127 t25608 t25204))
(.left false 906250000000000000000000000
(.stop 95 t25387 t25204)
(.stop 127 t25388 t25204))))
(.right false 141562500000000000000000000
(.left true 463012695312500000000000000
(.left false 968750000000000000000000000
(.stop 159 t25597 t25203)
(.right false 117968750000000000000000000
(.stop 127 t25598 t25603)
(.stop 127 t25598 t25604)))
(.left false 968750000000000000000000000
(.right false 117968750000000000000000000
(.stop 127 t25390 t25603)
(.stop 127 t25390 t25604))
(.right false 117968750000000000000000000
(.left true 496749267578125000000000000
(.stop 95 t25391 t25603)
(.stop 95 t25392 t25603))
(.stop 127 t25399 t25604))))
(.left true 463012695312500000000000000
(.left false 968750000000000000000000000
(.right false 165156250000000000000000000
(.stop 127 t25597 t25605)
(.stop 127 t25597 t25606))
(.right false 165156250000000000000000000
(.stop 127 t25598 t25605)
(.stop 127 t25598 t25606)))
(.left false 968750000000000000000000000
(.right false 165156250000000000000000000
(.stop 127 t25390 t25605)
(.stop 127 t25390 t25606))
(.right false 165156250000000000000000000
(.stop 127 t25399 t25605)
(.stop 127 t25399 t25606))))))))))
(.right false 283125000000000000000000000
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right false 235937500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t25584 t25189)
(.stop 127 t25586 t25189))
(.left false 812500000000000000000000000
(.stop 159 t25584 t25190)
(.stop 159 t25586 t25190)))
(.left true 402519531250000000000000000
(.right false 235937500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t25369 t25189)
(.left true 351333007812500000000000000
(.stop 127 t25587 t25189)
(.stop 159 t25588 t25189)))
(.left false 812500000000000000000000000
(.stop 191 t25369 t25190)
(.left true 351333007812500000000000000
(.stop 127 t25587 t25190)
(.stop 159 t25588 t25190))))
(.right false 235937500000000000000000000
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t25371 t25189)
(.stop 95 t25372 t25189))
(.left true 463012695312500000000000000
(.stop 159 t25373 t25189)
(.stop 127 t25374 t25189)))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t25371 t25190)
(.stop 95 t25372 t25190))
(.left true 463012695312500000000000000
(.stop 159 t25373 t25190)
(.stop 127 t25374 t25190))))))
(.left true 309453125000000000000000000
(.right false 235937500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t25589 t25189)
(.stop 159 t25590 t25189))
(.left false 937500000000000000000000000
(.stop 159 t25589 t25190)
(.stop 191 t25590 t25190)))
(.left true 402519531250000000000000000
(.right false 235937500000000000000000000
(.left false 937500000000000000000000000
(.left true 351333007812500000000000000
(.stop 159 t25591 t25189)
(.right false 212343750000000000000000000
(.stop 127 t25592 t25609)
(.stop 127 t25592 t25610)))
(.left true 351333007812500000000000000
(.right false 212343750000000000000000000
(.stop 127 t25593 t25609)
(.stop 127 t25593 t25610))
(.right false 212343750000000000000000000
(.stop 159 t25594 t25609)
(.stop 159 t25594 t25610))))
(.left false 937500000000000000000000000
(.left true 351333007812500000000000000
(.stop 159 t25591 t25190)
(.stop 191 t25592 t25190))
(.left true 351333007812500000000000000
(.stop 159 t25593 t25190)
(.right true 247500000000000000000000000
(.stop 95 t25594 t25611)
(.stop 159 t25594 t25612)))))
(.right false 235937500000000000000000000
(.left false 937500000000000000000000000
(.left true 463012695312500000000000000
(.left false 906250000000000000000000000
(.stop 127 t25607 t25189)
(.stop 159 t25608 t25189))
(.left false 906250000000000000000000000
(.stop 127 t25387 t25189)
(.stop 127 t25388 t25189)))
(.left true 463012695312500000000000000
(.left false 968750000000000000000000000
(.right false 212343750000000000000000000
(.stop 127 t25597 t25609)
(.stop 127 t25597 t25610))
(.right false 212343750000000000000000000
(.stop 127 t25598 t25609)
(.stop 127 t25598 t25610)))
(.left false 968750000000000000000000000
(.stop 159 t25390 t25189)
(.right false 212343750000000000000000000
(.stop 127 t25399 t25609)
(.stop 127 t25399 t25610)))))
(.left false 937500000000000000000000000
(.left true 463012695312500000000000000
(.stop 255 t25385 t25190)
(.stop 159 t25386 t25190))
(.left true 463012695312500000000000000
(.right true 247500000000000000000000000
(.stop 95 t25389 t25611)
(.stop 159 t25389 t25612))
(.left false 968750000000000000000000000
(.stop 127 t25390 t25190)
(.stop 127 t25399 t25190))))))))
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right false 330312500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t25584 t25191)
(.stop 159 t25586 t25191))
(.left false 812500000000000000000000000
(.stop 159 t25584 t25192)
(.stop 159 t25586 t25192)))
(.left true 402519531250000000000000000
(.right false 330312500000000000000000000
(.left false 812500000000000000000000000
(.stop 191 t25369 t25191)
(.stop 319 t25370 t25191))
(.left false 812500000000000000000000000
(.stop 159 t25369 t25192)
(.stop 159 t25370 t25192)))
(.left false 812500000000000000000000000
(.right false 330312500000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t25371 t25191)
(.stop 127 t25372 t25191))
(.stop 191 t25377 t25192))
(.right false 330312500000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t25373 t25191)
(.stop 127 t25374 t25191))
(.stop 255 t25525 t25192)))))
(.left true 309453125000000000000000000
(.right false 330312500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t25589 t25191)
(.stop 159 t25590 t25191))
(.left false 937500000000000000000000000
(.stop 159 t25589 t25192)
(.stop 159 t25590 t25192)))
(.left true 402519531250000000000000000
(.right false 330312500000000000000000000
(.left false 937500000000000000000000000
(.left true 351333007812500000000000000
(.stop 159 t25591 t25191)
(.stop 159 t25592 t25191))
(.left true 351333007812500000000000000
(.stop 159 t25593 t25191)
(.stop 159 t25594 t25191)))
(.left false 937500000000000000000000000
(.stop 159 t25383 t25192)
(.stop 159 t25384 t25192)))
(.left false 937500000000000000000000000
(.right false 330312500000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t25385 t25191)
(.stop 127 t25386 t25191))
(.left true 463012695312500000000000000
(.stop 127 t25385 t25192)
(.stop 127 t25386 t25192)))
(.right false 330312500000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t25389 t25191)
(.stop 127 t25406 t25191))
(.stop 319 t25516 t25192))))))))
(.left true 905078125000000000000000000
(.left false 875000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t25417 t25187)
(.stop 95 t25418 t25187))
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.stop 95 t25419 t25583)
(.stop 95 t25419 t25585))
(.right false 47187500000000000000000000
(.stop 95 t25420 t25583)
(.stop 95 t25420 t25585))))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t25417 t25188)
(.stop 95 t25418 t25188))
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.stop 95 t25419 t25203)
(.stop 95 t25419 t25204))
(.right false 141562500000000000000000000
(.stop 95 t25420 t25203)
(.stop 95 t25420 t25204)))))
(.left false 812500000000000000000000000
(.right false 94375000000000000000000000
(.stop 95 t25423 t25187)
(.stop 95 t25423 t25188))
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t25424 t25187)
(.stop 63 t25425 t25187))
(.left true 798051757812500000000000000
(.stop 95 t25424 t25188)
(.stop 63 t25425 t25188)))))
(.right false 283125000000000000000000000
(.left true 700332031250000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.stop 95 t25417 t25189)
(.stop 95 t25417 t25190))
(.stop 127 t25418 t25185))
(.right false 235937500000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t25419 t25189)
(.stop 95 t25420 t25189))
(.left true 611918945312500000000000000
(.stop 95 t25419 t25190)
(.stop 95 t25420 t25190))))
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t25426 t25185)
(.stop 63 t25427 t25185))
(.left true 798051757812500000000000000
(.stop 95 t25424 t25185)
(.stop 63 t25425 t25185))))
(.left true 700332031250000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t25417 t25186)
(.stop 127 t25418 t25186))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t25419 t25191)
(.stop 127 t25419 t25192))
(.right false 330312500000000000000000000
(.stop 95 t25420 t25191)
(.stop 95 t25420 t25192))))
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t25426 t25186)
(.stop 63 t25427 t25186))
(.left true 798051757812500000000000000
(.stop 95 t25424 t25186)
(.stop 63 t25425 t25186))))))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t25428 t25583)
(.stop 127 t25429 t25583))
(.left false 906250000000000000000000000
(.stop 95 t25428 t25585)
(.left true 571202392578125000000000000
(.stop 95 t25483 t25585)
(.stop 95 t25484 t25585))))
(.right false 47187500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t25430 t25583)
(.left true 654962158203125000000000000
(.stop 95 t25458 t25583)
(.stop 95 t25459 t25583)))
(.left false 906250000000000000000000000
(.stop 95 t25430 t25585)
(.left true 654962158203125000000000000
(.stop 95 t25458 t25585)
(.stop 95 t25459 t25585)))))
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.right true 247500000000000000000000000
(.stop 95 t25432 t25599)
(.stop 95 t25432 t25600))
(.right true 247500000000000000000000000
(.stop 95 t25433 t25599)
(.stop 95 t25433 t25600)))
(.left true 571202392578125000000000000
(.right true 247500000000000000000000000
(.right false 23593750000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25434 t25613)
(.stop 95 t25436 t25613))
(.left false 984375000000000000000000000
(.stop 95 t25434 t25614)
(.stop 95 t25436 t25614)))
(.stop 95 t25443 t25600))
(.right true 247500000000000000000000000
(.right false 23593750000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25438 t25613)
(.stop 127 t25439 t25613))
(.left false 984375000000000000000000000
(.stop 95 t25438 t25614)
(.stop 127 t25439 t25614)))
(.stop 95 t25462 t25600))))
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.right true 247500000000000000000000000
(.stop 95 t25432 t25601)
(.stop 95 t25432 t25602))
(.right true 247500000000000000000000000
(.stop 95 t25433 t25601)
(.stop 95 t25433 t25602)))
(.left true 571202392578125000000000000
(.right true 247500000000000000000000000
(.right false 70781250000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25434 t25615)
(.stop 95 t25436 t25615))
(.stop 127 t25443 t25616))
(.stop 95 t25443 t25602))
(.right true 247500000000000000000000000
(.right false 70781250000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25438 t25615)
(.stop 127 t25439 t25615))
(.left false 984375000000000000000000000
(.stop 95 t25438 t25616)
(.stop 127 t25439 t25616)))
(.stop 95 t25462 t25602)))))
(.right false 47187500000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.right true 247500000000000000000000000
(.stop 95 t25449 t25599)
(.stop 95 t25449 t25600))
(.stop 95 t25450 t25583))
(.left true 654962158203125000000000000
(.right true 247500000000000000000000000
(.right false 23593750000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25451 t25613)
(.left true 633149719238281250000000000
(.stop 95 t25453 t25613)
(.stop 95 t25454 t25613)))
(.left false 984375000000000000000000000
(.stop 95 t25451 t25614)
(.left true 633149719238281250000000000
(.stop 95 t25453 t25614)
(.stop 95 t25454 t25614))))
(.stop 95 t25469 t25600))
(.right true 247500000000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25455 t25599)
(.stop 95 t25456 t25599))
(.stop 95 t25457 t25600))))
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.right true 247500000000000000000000000
(.stop 95 t25449 t25601)
(.stop 95 t25449 t25602))
(.stop 95 t25450 t25585))
(.left true 654962158203125000000000000
(.right true 247500000000000000000000000
(.right false 70781250000000000000000000
(.left false 984375000000000000000000000
(.stop 95 t25451 t25615)
(.stop 127 t25452 t25615))
(.left false 984375000000000000000000000
(.stop 95 t25451 t25616)
(.stop 127 t25452 t25616)))
(.stop 95 t25469 t25602))
(.right true 247500000000000000000000000
(.right false 70781250000000000000000000
(.stop 95 t25457 t25615)
(.stop 95 t25457 t25616))
(.stop 95 t25457 t25602)))))))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t25428 t25203)
(.left true 571202392578125000000000000
(.stop 95 t25483 t25203)
(.stop 95 t25484 t25203)))
(.left false 906250000000000000000000000
(.stop 95 t25428 t25204)
(.stop 127 t25429 t25204)))
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t25430 t25203)
(.left true 654962158203125000000000000
(.stop 95 t25458 t25203)
(.stop 95 t25459 t25203)))
(.left false 906250000000000000000000000
(.stop 95 t25430 t25204)
(.stop 127 t25431 t25204))))
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.right true 247500000000000000000000000
(.stop 95 t25432 t25617)
(.stop 95 t25432 t25618))
(.right true 247500000000000000000000000
(.stop 95 t25433 t25617)
(.stop 95 t25433 t25618)))
(.left true 571202392578125000000000000
(.right true 247500000000000000000000000
(.right false 117968750000000000000000000
(.stop 95 t25443 t25619)
(.stop 95 t25443 t25620))
(.stop 127 t25443 t25618))
(.right true 247500000000000000000000000
(.right false 117968750000000000000000000
(.stop 127 t25462 t25619)
(.stop 95 t25462 t25620))
(.stop 95 t25462 t25618))))
(.left false 968750000000000000000000000
(.left true 571202392578125000000000000
(.stop 127 t25432 t25204)
(.stop 127 t25433 t25204))
(.left true 571202392578125000000000000
(.right false 165156250000000000000000000
(.stop 127 t25443 t25605)
(.stop 95 t25443 t25606))
(.right false 165156250000000000000000000
(.stop 127 t25462 t25605)
(.stop 95 t25462 t25606)))))
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.right true 247500000000000000000000000
(.stop 95 t25449 t25617)
(.stop 95 t25449 t25618))
(.stop 95 t25450 t25203))
(.left true 654962158203125000000000000
(.right true 247500000000000000000000000
(.right false 117968750000000000000000000
(.stop 127 t25469 t25619)
(.stop 95 t25469 t25620))
(.stop 95 t25469 t25618))
(.right true 247500000000000000000000000
(.stop 127 t25457 t25617)
(.stop 95 t25457 t25618))))
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 127 t25449 t25204)
(.stop 95 t25450 t25204))
(.left true 654962158203125000000000000
(.right true 247500000000000000000000000
(.stop 127 t25469 t25621)
(.stop 95 t25469 t25622))
(.stop 127 t25457 t25204)))))))
(.left false 937500000000000000000000000
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.left false 906250000000000000000000000
(.stop 95 t25470 t25187)
(.stop 95 t25471 t25187))
(.stop 63 t25472 t25187))
(.left true 798051757812500000000000000
(.right false 141562500000000000000000000
(.stop 95 t25473 t25203)
(.stop 95 t25473 t25204))
(.stop 63 t25472 t25188)))
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.left false 968750000000000000000000000
(.right false 47187500000000000000000000
(.stop 95 t25474 t25583)
(.stop 95 t25474 t25585))
(.right false 47187500000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t25475 t25583)
(.stop 95 t25476 t25583))
(.left true 748028564453125000000000000
(.stop 95 t25475 t25585)
(.stop 95 t25476 t25585))))
(.stop 95 t25477 t25187))
(.left true 798051757812500000000000000
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t25474 t25203)
(.left true 748028564453125000000000000
(.stop 95 t25475 t25203)
(.stop 95 t25476 t25203)))
(.left false 968750000000000000000000000
(.stop 95 t25474 t25204)
(.stop 127 t25478 t25204)))
(.stop 127 t25477 t25188)))))
(.right false 283125000000000000000000000
(.left true 700332031250000000000000000
(.left false 937500000000000000000000000
(.right false 235937500000000000000000000
(.left true 611918945312500000000000000
(.left false 906250000000000000000000000
(.stop 95 t25428 t25189)
(.stop 127 t25429 t25189))
(.left false 906250000000000000000000000
(.stop 95 t25430 t25189)
(.stop 127 t25431 t25189)))
(.left true 611918945312500000000000000
(.stop 127 t25481 t25190)
(.stop 127 t25482 t25190)))
(.right false 235937500000000000000000000
(.left true 611918945312500000000000000
(.left false 968750000000000000000000000
(.stop 127 t25485 t25189)
(.stop 255 t25486 t25189))
(.left false 968750000000000000000000000
(.stop 127 t25487 t25189)
(.left true 654962158203125000000000000
(.stop 127 t25469 t25189)
(.stop 95 t25457 t25189))))
(.left true 611918945312500000000000000
(.stop 159 t25493 t25190)
(.stop 191 t25496 t25190))))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right false 235937500000000000000000000
(.stop 95 t25473 t25189)
(.stop 95 t25473 t25190))
(.stop 95 t25472 t25185))
(.left true 798051757812500000000000000
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t25474 t25189)
(.stop 95 t25478 t25189))
(.stop 127 t25503 t25190))
(.stop 127 t25477 t25185))))
(.left true 700332031250000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t25481 t25191)
(.stop 127 t25481 t25192))
(.right false 330312500000000000000000000
(.stop 127 t25482 t25191)
(.stop 127 t25482 t25192)))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t25493 t25191)
(.stop 127 t25493 t25192))
(.right false 330312500000000000000000000
(.stop 127 t25496 t25191)
(.stop 127 t25496 t25192))))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.stop 159 t25473 t25186)
(.stop 95 t25472 t25186))
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.stop 127 t25503 t25191)
(.stop 95 t25503 t25192))
(.stop 95 t25477 t25186)))))))
(.left false 875000000000000000000000000
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t25504 t25184)
(.stop 63 t25505 t25184))
(.left false 812500000000000000000000000
(.stop 63 t25504 t25573)
(.right false 283125000000000000000000000
(.stop 63 t25505 t25185)
(.stop 63 t25505 t25186))))
(.right false 188750000000000000000000000
(.stop 47 t25506 t25184)
(.stop 47 t25506 t25573)))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t25507 t25184)
(.left true 1021411132812500000000000000
(.stop 95 t25508 t25184)
(.stop 47 t25509 t25184)))
(.left false 937500000000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t25507 t25185)
(.stop 63 t25507 t25186))
(.right false 283125000000000000000000000
(.stop 95 t25550 t25185)
(.stop 95 t25550 t25186))))
(.right false 188750000000000000000000000
(.stop 63 t25510 t25184)
(.left false 937500000000000000000000000
(.stop 47 t25511 t25573)
(.stop 47 t25512 t25573)))))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 875000000000000000000000000
(.right false 471875000000000000000000000
(.left true 309453125000000000000000000
(.right false 424687500000000000000000000
(.stop 319 t25368 t25209)
(.stop 191 t25368 t25210))
(.left true 402519531250000000000000000
(.right false 424687500000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t25369 t25209)
(.stop 159 t25370 t25209))
(.left false 812500000000000000000000000
(.stop 159 t25369 t25210)
(.stop 159 t25370 t25210)))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t25371 t25193)
(.stop 127 t25372 t25193))
(.right false 424687500000000000000000000
(.stop 159 t25525 t25209)
(.stop 159 t25525 t25210)))))
(.left true 309453125000000000000000000
(.right false 519062500000000000000000000
(.stop 159 t25368 t25623)
(.stop 159 t25368 t25624))
(.left true 402519531250000000000000000
(.left false 812500000000000000000000000
(.stop 191 t25369 t25194)
(.stop 191 t25370 t25194))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t25371 t25194)
(.stop 127 t25372 t25194))
(.left true 463012695312500000000000000
(.stop 127 t25373 t25194)
(.stop 127 t25374 t25194))))))
(.right false 471875000000000000000000000
(.left true 309453125000000000000000000
(.right false 424687500000000000000000000
(.stop 255 t25382 t25209)
(.stop 159 t25382 t25210))
(.left true 402519531250000000000000000
(.right false 424687500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t25383 t25209)
(.stop 159 t25384 t25209))
(.stop 255 t25405 t25210))
(.left false 937500000000000000000000000
(.right false 424687500000000000000000000
(.stop 159 t25515 t25209)
(.stop 127 t25515 t25210))
(.right false 424687500000000000000000000
(.stop 159 t25516 t25209)
(.stop 127 t25516 t25210)))))
(.left true 309453125000000000000000000
(.stop 255 t25382 t25194)
(.left true 402519531250000000000000000
(.left false 937500000000000000000000000
(.stop 159 t25383 t25194)
(.stop 159 t25384 t25194))
(.left false 937500000000000000000000000
(.stop 191 t25515 t25194)
(.stop 159 t25516 t25194))))))
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.stop 159 t25368 t25201)
(.stop 159 t25368 t25202))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t25369 t25201)
(.stop 159 t25370 t25201))
(.stop 191 t25402 t25202))
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t25371 t25201)
(.stop 127 t25372 t25201))
(.left true 463012695312500000000000000
(.stop 127 t25373 t25201)
(.stop 127 t25374 t25201)))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t25371 t25202)
(.stop 159 t25372 t25202))
(.stop 255 t25525 t25202)))))
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.stop 159 t25382 t25201)
(.stop 127 t25382 t25202))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 191 t25405 t25201)
(.stop 159 t25405 t25202))
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t25515 t25201)
(.stop 159 t25516 t25201))
(.left false 937500000000000000000000000
(.stop 159 t25515 t25202)
(.stop 159 t25516 t25202)))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 875000000000000000000000000
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t25417 t25193)
(.stop 127 t25418 t25193))
(.left true 611918945312500000000000000
(.stop 159 t25419 t25193)
(.stop 127 t25420 t25193)))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t25417 t25194)
(.stop 127 t25418 t25194))
(.left true 611918945312500000000000000
(.stop 159 t25419 t25194)
(.stop 127 t25420 t25194))))
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t25426 t25193)
(.stop 63 t25427 t25193))
(.left true 798051757812500000000000000
(.stop 95 t25424 t25193)
(.stop 95 t25425 t25193)))
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t25426 t25194)
(.stop 63 t25427 t25194))
(.left true 798051757812500000000000000
(.stop 95 t25424 t25194)
(.stop 95 t25425 t25194)))))
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t25481 t25193)
(.stop 159 t25482 t25193))
(.left true 611918945312500000000000000
(.stop 159 t25493 t25193)
(.stop 159 t25496 t25193)))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t25481 t25194)
(.stop 127 t25482 t25194))
(.left true 611918945312500000000000000
(.stop 127 t25493 t25194)
(.stop 127 t25496 t25194))))
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.stop 127 t25473 t25193)
(.stop 95 t25472 t25193))
(.left true 798051757812500000000000000
(.stop 127 t25503 t25193)
(.stop 95 t25477 t25193)))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.stop 127 t25473 t25194)
(.stop 95 t25472 t25194))
(.left true 798051757812500000000000000
(.stop 127 t25503 t25194)
(.stop 95 t25477 t25194))))))
(.left false 875000000000000000000000000
(.left true 700332031250000000000000000
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t25417 t25201)
(.stop 127 t25418 t25201))
(.left true 611918945312500000000000000
(.stop 159 t25419 t25201)
(.stop 127 t25420 t25201)))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t25417 t25202)
(.stop 127 t25418 t25202))
(.left true 611918945312500000000000000
(.stop 159 t25419 t25202)
(.stop 127 t25420 t25202))))
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t25426 t25201)
(.stop 63 t25427 t25201))
(.left true 798051757812500000000000000
(.stop 95 t25426 t25202)
(.stop 63 t25427 t25202)))
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t25424 t25201)
(.stop 95 t25425 t25201))
(.left true 798051757812500000000000000
(.stop 127 t25424 t25202)
(.stop 95 t25425 t25202)))))
(.left true 700332031250000000000000000
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t25481 t25201)
(.stop 127 t25482 t25201))
(.left true 611918945312500000000000000
(.stop 127 t25493 t25201)
(.stop 127 t25496 t25201)))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t25481 t25202)
(.stop 127 t25482 t25202))
(.left true 611918945312500000000000000
(.stop 127 t25493 t25202)
(.stop 127 t25496 t25202))))
(.left false 937500000000000000000000000
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.stop 127 t25473 t25201)
(.stop 95 t25472 t25201))
(.left true 798051757812500000000000000
(.stop 127 t25473 t25202)
(.stop 95 t25472 t25202)))
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.stop 127 t25503 t25201)
(.stop 95 t25477 t25201))
(.left true 798051757812500000000000000
(.stop 127 t25503 t25202)
(.stop 95 t25477 t25202)))))))
(.left false 875000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 812500000000000000000000000
(.stop 63 t25504 t25575)
(.stop 127 t25505 t25575))
(.stop 47 t25506 t25575))
(.left true 1147050781250000000000000000
(.left false 812500000000000000000000000
(.stop 63 t25504 t25217)
(.stop 95 t25505 t25217))
(.stop 47 t25506 t25217)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 937500000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t25507 t25193)
(.stop 63 t25507 t25194))
(.right false 471875000000000000000000000
(.stop 95 t25550 t25193)
(.stop 95 t25550 t25194)))
(.stop 95 t25510 t25575))
(.left true 1147050781250000000000000000
(.left false 937500000000000000000000000
(.stop 159 t25507 t25217)
(.left true 1021411132812500000000000000
(.stop 95 t25508 t25217)
(.stop 63 t25509 t25217)))
(.stop 63 t25510 t25217))))))))
(.left false 750000000000000000000000000
(.left true 2915312500000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left false 625000000000000000000000000
(.stop 31 t25551 t25574)
(.stop 31 t25552 t25574))
(.left false 625000000000000000000000000
(.stop 31 t25551 t25576)
(.stop 47 t25552 t25576)))
(.left false 625000000000000000000000000
(.stop 23 t25555 t25577)
(.stop 31 t25556 t25577)))
(.left true 3883203125000000000000000000
(.left false 625000000000000000000000000
(.stop 15 t25557 t25577)
(.stop 15 t25558 t25577))
(.left false 625000000000000000000000000
(.stop 15 t25559 t25577)
(.stop 15 t25560 t25577))))
(.left true 2915312500000000000000000000
(.left false 875000000000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.stop 31 t25561 t25574)
(.stop 23 t25562 t25574))
(.left true 1742675781250000000000000000
(.stop 31 t25561 t25576)
(.stop 23 t25562 t25576)))
(.right false 377500000000000000000000000
(.stop 23 t25563 t25574)
(.stop 23 t25563 t25576)))
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.stop 47 t25564 t25574)
(.stop 23 t25565 t25574))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.stop 31 t25564 t25575)
(.stop 31 t25564 t25217))
(.stop 31 t25565 t25576)))
(.right false 377500000000000000000000000
(.stop 31 t25566 t25574)
(.stop 31 t25566 t25576))))
(.left false 875000000000000000000000000
(.left true 3883203125000000000000000000
(.stop 23 t25567 t25577)
(.stop 15 t25568 t25577))
(.left true 3883203125000000000000000000
(.left true 3380644531250000000000000000
(.stop 15 t25569 t25577)
(.stop 15 t25570 t25577))
(.left true 4422988281250000000000000000
(.stop 15 t25571 t25577)
(.stop 11 t25572 t25577))))))))

theorem tree00_ok : Route.test 92 359 61130661128479 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R049
