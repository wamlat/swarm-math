import Subthree.CheckedTree
import Subthree.Sides.Part276
import Subthree.Sides.Part277
import Subthree.Sides.Part278
import Subthree.Sides.Part279
import Subthree.Sides.Part280
import Subthree.Sides.Part281
import Subthree.Sides.Part282
import Subthree.Sides.Part283
import Subthree.Sides.Part314
import Subthree.Sides.Part315
import Subthree.Sides.Part316
import Subthree.Sides.Part317
import Subthree.Sides.Part318
import Subthree.Sides.Part319
import Subthree.Sides.Part320
import Subthree.Sides.Part321
import Subthree.Sides.Part322
import Subthree.Sides.Part323
import Subthree.Sides.Part324

/-! All 4029 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R050
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b3,12,9,-3,86834464,61104327457315⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨240,92,0,30⟩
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

def t21160 : Card gx false := ⟨Group276.side21160,Group276.side21160_sound⟩
def t25129 : Card gy true := ⟨Group314.side25129,Group314.side25129_sound⟩
def t21162 : Card gx false := ⟨Group276.side21162,Group276.side21162_sound⟩
def t25131 : Card gy true := ⟨Group314.side25131,Group314.side25131_sound⟩
def t21164 : Card gx false := ⟨Group276.side21164,Group276.side21164_sound⟩
def t25133 : Card gy true := ⟨Group314.side25133,Group314.side25133_sound⟩
def t25134 : Card gy true := ⟨Group314.side25134,Group314.side25134_sound⟩
def t21165 : Card gx false := ⟨Group276.side21165,Group276.side21165_sound⟩
def t21166 : Card gx false := ⟨Group276.side21166,Group276.side21166_sound⟩
def t25137 : Card gy true := ⟨Group314.side25137,Group314.side25137_sound⟩
def t25138 : Card gy true := ⟨Group314.side25138,Group314.side25138_sound⟩
def t25140 : Card gy true := ⟨Group314.side25140,Group314.side25140_sound⟩
def t25141 : Card gy true := ⟨Group314.side25141,Group314.side25141_sound⟩
def t25145 : Card gy true := ⟨Group314.side25145,Group314.side25145_sound⟩
def t25146 : Card gy true := ⟨Group314.side25146,Group314.side25146_sound⟩
def t25143 : Card gy true := ⟨Group314.side25143,Group314.side25143_sound⟩
def t25144 : Card gy true := ⟨Group314.side25144,Group314.side25144_sound⟩
def t21222 : Card gx false := ⟨Group277.side21222,Group277.side21222_sound⟩
def t21223 : Card gx false := ⟨Group277.side21223,Group277.side21223_sound⟩
def t21178 : Card gx false := ⟨Group276.side21178,Group276.side21178_sound⟩
def t21179 : Card gx false := ⟨Group276.side21179,Group276.side21179_sound⟩
def t21169 : Card gx false := ⟨Group276.side21169,Group276.side21169_sound⟩
def t21170 : Card gx false := ⟨Group276.side21170,Group276.side21170_sound⟩
def t25149 : Card gy true := ⟨Group314.side25149,Group314.side25149_sound⟩
def t25150 : Card gy true := ⟨Group314.side25150,Group314.side25150_sound⟩
def t21224 : Card gx false := ⟨Group277.side21224,Group277.side21224_sound⟩
def t21226 : Card gx false := ⟨Group277.side21226,Group277.side21226_sound⟩
def t25153 : Card gy true := ⟨Group314.side25153,Group314.side25153_sound⟩
def t25154 : Card gy true := ⟨Group314.side25154,Group314.side25154_sound⟩
def t21229 : Card gx false := ⟨Group277.side21229,Group277.side21229_sound⟩
def t21230 : Card gx false := ⟨Group277.side21230,Group277.side21230_sound⟩
def t21182 : Card gx false := ⟨Group276.side21182,Group276.side21182_sound⟩
def t21183 : Card gx false := ⟨Group276.side21183,Group276.side21183_sound⟩
def t21186 : Card gx false := ⟨Group276.side21186,Group276.side21186_sound⟩
def t21187 : Card gx false := ⟨Group276.side21187,Group276.side21187_sound⟩
def t21184 : Card gx false := ⟨Group276.side21184,Group276.side21184_sound⟩
def t21185 : Card gx false := ⟨Group276.side21185,Group276.side21185_sound⟩
def t21188 : Card gx false := ⟨Group276.side21188,Group276.side21188_sound⟩
def t25156 : Card gy true := ⟨Group314.side25156,Group314.side25156_sound⟩
def t25157 : Card gy true := ⟨Group314.side25157,Group314.side25157_sound⟩
def t21189 : Card gx false := ⟨Group276.side21189,Group276.side21189_sound⟩
def t21190 : Card gx false := ⟨Group276.side21190,Group276.side21190_sound⟩
def t21191 : Card gx false := ⟨Group276.side21191,Group276.side21191_sound⟩
def t21192 : Card gx false := ⟨Group276.side21192,Group276.side21192_sound⟩
def t21193 : Card gx false := ⟨Group276.side21193,Group276.side21193_sound⟩
def t21196 : Card gx false := ⟨Group276.side21196,Group276.side21196_sound⟩
def t21197 : Card gx false := ⟨Group276.side21197,Group276.side21197_sound⟩
def t25329 : Card gy true := ⟨Group316.side25329,Group316.side25329_sound⟩
def t25330 : Card gy true := ⟨Group316.side25330,Group316.side25330_sound⟩
def t25170 : Card gy true := ⟨Group314.side25170,Group314.side25170_sound⟩
def t21200 : Card gx false := ⟨Group276.side21200,Group276.side21200_sound⟩
def t25169 : Card gy true := ⟨Group314.side25169,Group314.side25169_sound⟩
def t21201 : Card gx false := ⟨Group276.side21201,Group276.side21201_sound⟩
def t21202 : Card gx false := ⟨Group276.side21202,Group276.side21202_sound⟩
def t21203 : Card gx false := ⟨Group276.side21203,Group276.side21203_sound⟩
def t21204 : Card gx false := ⟨Group276.side21204,Group276.side21204_sound⟩
def t25323 : Card gy true := ⟨Group316.side25323,Group316.side25323_sound⟩
def t25324 : Card gy true := ⟨Group316.side25324,Group316.side25324_sound⟩
def t21205 : Card gx false := ⟨Group276.side21205,Group276.side21205_sound⟩
def t21206 : Card gx false := ⟨Group276.side21206,Group276.side21206_sound⟩
def t21209 : Card gx false := ⟨Group276.side21209,Group276.side21209_sound⟩
def t21210 : Card gx false := ⟨Group276.side21210,Group276.side21210_sound⟩
def t21211 : Card gx false := ⟨Group276.side21211,Group276.side21211_sound⟩
def t21212 : Card gx false := ⟨Group276.side21212,Group276.side21212_sound⟩
def t21237 : Card gx false := ⟨Group277.side21237,Group277.side21237_sound⟩
def t21238 : Card gx false := ⟨Group277.side21238,Group277.side21238_sound⟩
def t25175 : Card gy true := ⟨Group315.side25175,Group315.side25175_sound⟩
def t25176 : Card gy true := ⟨Group315.side25176,Group315.side25176_sound⟩
def t25184 : Card gy true := ⟨Group315.side25184,Group315.side25184_sound⟩
def t25185 : Card gy true := ⟨Group315.side25185,Group315.side25185_sound⟩
def t25186 : Card gy true := ⟨Group315.side25186,Group315.side25186_sound⟩
def t25187 : Card gy true := ⟨Group315.side25187,Group315.side25187_sound⟩
def t25188 : Card gy true := ⟨Group315.side25188,Group315.side25188_sound⟩
def t25193 : Card gy true := ⟨Group315.side25193,Group315.side25193_sound⟩
def t25194 : Card gy true := ⟨Group315.side25194,Group315.side25194_sound⟩
def t25625 : Card gx false := ⟨Group319.side25625,Group319.side25625_sound⟩
def t25626 : Card gx false := ⟨Group319.side25626,Group319.side25626_sound⟩
def t21227 : Card gx false := ⟨Group277.side21227,Group277.side21227_sound⟩
def t21228 : Card gx false := ⟨Group277.side21228,Group277.side21228_sound⟩
def t25627 : Card gx false := ⟨Group319.side25627,Group319.side25627_sound⟩
def t25628 : Card gx false := ⟨Group319.side25628,Group319.side25628_sound⟩
def t25629 : Card gx false := ⟨Group319.side25629,Group319.side25629_sound⟩
def t25201 : Card gy true := ⟨Group315.side25201,Group315.side25201_sound⟩
def t25630 : Card gx false := ⟨Group319.side25630,Group319.side25630_sound⟩
def t25202 : Card gy true := ⟨Group315.side25202,Group315.side25202_sound⟩
def t25631 : Card gx false := ⟨Group319.side25631,Group319.side25631_sound⟩
def t25632 : Card gx false := ⟨Group319.side25632,Group319.side25632_sound⟩
def t25633 : Card gx false := ⟨Group319.side25633,Group319.side25633_sound⟩
def t25634 : Card gx false := ⟨Group319.side25634,Group319.side25634_sound⟩
def t25191 : Card gy true := ⟨Group315.side25191,Group315.side25191_sound⟩
def t25192 : Card gy true := ⟨Group315.side25192,Group315.side25192_sound⟩
def t25189 : Card gy true := ⟨Group315.side25189,Group315.side25189_sound⟩
def t25190 : Card gy true := ⟨Group315.side25190,Group315.side25190_sound⟩
def t21240 : Card gx false := ⟨Group277.side21240,Group277.side21240_sound⟩
def t25209 : Card gy true := ⟨Group315.side25209,Group315.side25209_sound⟩
def t25210 : Card gy true := ⟨Group315.side25210,Group315.side25210_sound⟩
def t21233 : Card gx false := ⟨Group277.side21233,Group277.side21233_sound⟩
def t21234 : Card gx false := ⟨Group277.side21234,Group277.side21234_sound⟩
def t21235 : Card gx false := ⟨Group277.side21235,Group277.side21235_sound⟩
def t21236 : Card gx false := ⟨Group277.side21236,Group277.side21236_sound⟩
def t21239 : Card gx false := ⟨Group277.side21239,Group277.side21239_sound⟩
def t25635 : Card gx false := ⟨Group319.side25635,Group319.side25635_sound⟩
def t25636 : Card gx false := ⟨Group319.side25636,Group319.side25636_sound⟩
def t21241 : Card gx false := ⟨Group277.side21241,Group277.side21241_sound⟩
def t21242 : Card gx false := ⟨Group277.side21242,Group277.side21242_sound⟩
def t21243 : Card gx false := ⟨Group277.side21243,Group277.side21243_sound⟩
def t21244 : Card gx false := ⟨Group277.side21244,Group277.side21244_sound⟩
def t21245 : Card gx false := ⟨Group277.side21245,Group277.side21245_sound⟩
def t21246 : Card gx false := ⟨Group277.side21246,Group277.side21246_sound⟩
def t21247 : Card gx false := ⟨Group277.side21247,Group277.side21247_sound⟩
def t21248 : Card gx false := ⟨Group277.side21248,Group277.side21248_sound⟩
def t21249 : Card gx false := ⟨Group277.side21249,Group277.side21249_sound⟩
def t21250 : Card gx false := ⟨Group277.side21250,Group277.side21250_sound⟩
def t21251 : Card gx false := ⟨Group277.side21251,Group277.side21251_sound⟩
def t21252 : Card gx false := ⟨Group277.side21252,Group277.side21252_sound⟩
def t25228 : Card gy true := ⟨Group315.side25228,Group315.side25228_sound⟩
def t21254 : Card gx false := ⟨Group277.side21254,Group277.side21254_sound⟩
def t21257 : Card gx false := ⟨Group277.side21257,Group277.side21257_sound⟩
def t25232 : Card gy true := ⟨Group315.side25232,Group315.side25232_sound⟩
def t25233 : Card gy true := ⟨Group315.side25233,Group315.side25233_sound⟩
def t21258 : Card gx false := ⟨Group277.side21258,Group277.side21258_sound⟩
def t21259 : Card gx false := ⟨Group277.side21259,Group277.side21259_sound⟩
def t21260 : Card gx false := ⟨Group277.side21260,Group277.side21260_sound⟩
def t21261 : Card gx false := ⟨Group277.side21261,Group277.side21261_sound⟩
def t21262 : Card gx false := ⟨Group277.side21262,Group277.side21262_sound⟩
def t21263 : Card gx false := ⟨Group277.side21263,Group277.side21263_sound⟩
def t21264 : Card gx false := ⟨Group277.side21264,Group277.side21264_sound⟩
def t25637 : Card gx false := ⟨Group319.side25637,Group319.side25637_sound⟩
def t25638 : Card gx false := ⟨Group319.side25638,Group319.side25638_sound⟩
def t21265 : Card gx false := ⟨Group277.side21265,Group277.side21265_sound⟩
def t25139 : Card gy true := ⟨Group314.side25139,Group314.side25139_sound⟩
def t21266 : Card gx false := ⟨Group277.side21266,Group277.side21266_sound⟩
def t21267 : Card gx false := ⟨Group277.side21267,Group277.side21267_sound⟩
def t21268 : Card gx false := ⟨Group277.side21268,Group277.side21268_sound⟩
def t25639 : Card gy true := ⟨Group319.side25639,Group319.side25639_sound⟩
def t25640 : Card gx false := ⟨Group319.side25640,Group319.side25640_sound⟩
def t25641 : Card gy true := ⟨Group319.side25641,Group319.side25641_sound⟩
def t25642 : Card gx false := ⟨Group319.side25642,Group319.side25642_sound⟩
def t25142 : Card gy true := ⟨Group314.side25142,Group314.side25142_sound⟩
def t25643 : Card gy true := ⟨Group319.side25643,Group319.side25643_sound⟩
def t25644 : Card gy true := ⟨Group319.side25644,Group319.side25644_sound⟩
def t25645 : Card gx false := ⟨Group319.side25645,Group319.side25645_sound⟩
def t25646 : Card gx false := ⟨Group319.side25646,Group319.side25646_sound⟩
def t21273 : Card gx false := ⟨Group277.side21273,Group277.side21273_sound⟩
def t21274 : Card gx false := ⟨Group277.side21274,Group277.side21274_sound⟩
def t21275 : Card gx false := ⟨Group277.side21275,Group277.side21275_sound⟩
def t21276 : Card gx false := ⟨Group277.side21276,Group277.side21276_sound⟩
def t21277 : Card gx false := ⟨Group277.side21277,Group277.side21277_sound⟩
def t21279 : Card gx false := ⟨Group277.side21279,Group277.side21279_sound⟩
def t21280 : Card gx false := ⟨Group277.side21280,Group277.side21280_sound⟩
def t21281 : Card gx false := ⟨Group277.side21281,Group277.side21281_sound⟩
def t21282 : Card gx false := ⟨Group277.side21282,Group277.side21282_sound⟩
def t21283 : Card gx false := ⟨Group277.side21283,Group277.side21283_sound⟩
def t21284 : Card gx false := ⟨Group277.side21284,Group277.side21284_sound⟩
def t21285 : Card gx false := ⟨Group277.side21285,Group277.side21285_sound⟩
def t21286 : Card gx false := ⟨Group277.side21286,Group277.side21286_sound⟩
def t21287 : Card gx false := ⟨Group277.side21287,Group277.side21287_sound⟩
def t21296 : Card gx false := ⟨Group277.side21296,Group277.side21296_sound⟩
def t21297 : Card gx false := ⟨Group277.side21297,Group277.side21297_sound⟩
def t21288 : Card gx false := ⟨Group277.side21288,Group277.side21288_sound⟩
def t21289 : Card gx false := ⟨Group277.side21289,Group277.side21289_sound⟩
def t21290 : Card gx false := ⟨Group277.side21290,Group277.side21290_sound⟩
def t21291 : Card gx false := ⟨Group277.side21291,Group277.side21291_sound⟩
def t25357 : Card gy true := ⟨Group316.side25357,Group316.side25357_sound⟩
def t21306 : Card gx false := ⟨Group277.side21306,Group277.side21306_sound⟩
def t21307 : Card gx false := ⟨Group277.side21307,Group277.side21307_sound⟩
def t21300 : Card gx false := ⟨Group277.side21300,Group277.side21300_sound⟩
def t21301 : Card gx false := ⟨Group277.side21301,Group277.side21301_sound⟩
def t21298 : Card gx false := ⟨Group277.side21298,Group277.side21298_sound⟩
def t21299 : Card gx false := ⟨Group277.side21299,Group277.side21299_sound⟩
def t21316 : Card gx false := ⟨Group278.side21316,Group278.side21316_sound⟩
def t21317 : Card gx false := ⟨Group278.side21317,Group278.side21317_sound⟩
def t25261 : Card gy true := ⟨Group315.side25261,Group315.side25261_sound⟩
def t25262 : Card gy true := ⟨Group315.side25262,Group315.side25262_sound⟩
def t25356 : Card gy true := ⟨Group316.side25356,Group316.side25356_sound⟩
def t25647 : Card gx false := ⟨Group319.side25647,Group319.side25647_sound⟩
def t25648 : Card gx false := ⟨Group319.side25648,Group319.side25648_sound⟩
def t21292 : Card gx false := ⟨Group277.side21292,Group277.side21292_sound⟩
def t21293 : Card gx false := ⟨Group277.side21293,Group277.side21293_sound⟩
def t25649 : Card gx false := ⟨Group319.side25649,Group319.side25649_sound⟩
def t25650 : Card gx false := ⟨Group319.side25650,Group319.side25650_sound⟩
def t25651 : Card gx false := ⟨Group319.side25651,Group319.side25651_sound⟩
def t25652 : Card gx false := ⟨Group319.side25652,Group319.side25652_sound⟩
def t21717 : Card gx false := ⟨Group282.side21717,Group282.side21717_sound⟩
def t21718 : Card gx false := ⟨Group282.side21718,Group282.side21718_sound⟩
def t21294 : Card gx false := ⟨Group277.side21294,Group277.side21294_sound⟩
def t21295 : Card gx false := ⟨Group277.side21295,Group277.side21295_sound⟩
def t25653 : Card gx false := ⟨Group319.side25653,Group319.side25653_sound⟩
def t25654 : Card gx false := ⟨Group319.side25654,Group319.side25654_sound⟩
def t25331 : Card gy true := ⟨Group316.side25331,Group316.side25331_sound⟩
def t25655 : Card gx false := ⟨Group319.side25655,Group319.side25655_sound⟩
def t25656 : Card gy true := ⟨Group319.side25656,Group319.side25656_sound⟩
def t25657 : Card gy true := ⟨Group319.side25657,Group319.side25657_sound⟩
def t25658 : Card gx false := ⟨Group319.side25658,Group319.side25658_sound⟩
def t25659 : Card gx false := ⟨Group319.side25659,Group319.side25659_sound⟩
def t25660 : Card gx false := ⟨Group319.side25660,Group319.side25660_sound⟩
def t21308 : Card gx false := ⟨Group277.side21308,Group277.side21308_sound⟩
def t21309 : Card gx false := ⟨Group277.side21309,Group277.side21309_sound⟩
def t25336 : Card gy true := ⟨Group316.side25336,Group316.side25336_sound⟩
def t21312 : Card gx false := ⟨Group277.side21312,Group277.side21312_sound⟩
def t21313 : Card gx false := ⟨Group277.side21313,Group277.side21313_sound⟩
def t25661 : Card gy true := ⟨Group319.side25661,Group319.side25661_sound⟩
def t25662 : Card gy true := ⟨Group319.side25662,Group319.side25662_sound⟩
def t25663 : Card gx false := ⟨Group320.side25663,Group320.side25663_sound⟩
def t25664 : Card gx false := ⟨Group320.side25664,Group320.side25664_sound⟩
def t25665 : Card gx false := ⟨Group320.side25665,Group320.side25665_sound⟩
def t25666 : Card gy true := ⟨Group320.side25666,Group320.side25666_sound⟩
def t25667 : Card gx false := ⟨Group320.side25667,Group320.side25667_sound⟩
def t25668 : Card gy true := ⟨Group320.side25668,Group320.side25668_sound⟩
def t25669 : Card gy true := ⟨Group320.side25669,Group320.side25669_sound⟩
def t25670 : Card gx false := ⟨Group320.side25670,Group320.side25670_sound⟩
def t25671 : Card gx false := ⟨Group320.side25671,Group320.side25671_sound⟩
def t25672 : Card gy true := ⟨Group320.side25672,Group320.side25672_sound⟩
def t25673 : Card gy true := ⟨Group320.side25673,Group320.side25673_sound⟩
def t25674 : Card gx false := ⟨Group320.side25674,Group320.side25674_sound⟩
def t25675 : Card gx false := ⟨Group320.side25675,Group320.side25675_sound⟩
def t25676 : Card gx false := ⟨Group320.side25676,Group320.side25676_sound⟩
def t25677 : Card gx false := ⟨Group320.side25677,Group320.side25677_sound⟩
def t25678 : Card gx false := ⟨Group320.side25678,Group320.side25678_sound⟩
def t25679 : Card gx false := ⟨Group320.side25679,Group320.side25679_sound⟩
def t25334 : Card gy true := ⟨Group316.side25334,Group316.side25334_sound⟩
def t25335 : Card gy true := ⟨Group316.side25335,Group316.side25335_sound⟩
def t21320 : Card gx false := ⟨Group278.side21320,Group278.side21320_sound⟩
def t21321 : Card gx false := ⟨Group278.side21321,Group278.side21321_sound⟩
def t21322 : Card gx false := ⟨Group278.side21322,Group278.side21322_sound⟩
def t21323 : Card gx false := ⟨Group278.side21323,Group278.side21323_sound⟩
def t21326 : Card gx false := ⟨Group278.side21326,Group278.side21326_sound⟩
def t21327 : Card gx false := ⟨Group278.side21327,Group278.side21327_sound⟩
def t21325 : Card gx false := ⟨Group278.side21325,Group278.side21325_sound⟩
def t21344 : Card gx false := ⟨Group278.side21344,Group278.side21344_sound⟩
def t21345 : Card gx false := ⟨Group278.side21345,Group278.side21345_sound⟩
def t21328 : Card gx false := ⟨Group278.side21328,Group278.side21328_sound⟩
def t21329 : Card gx false := ⟨Group278.side21329,Group278.side21329_sound⟩
def t21330 : Card gx false := ⟨Group278.side21330,Group278.side21330_sound⟩
def t21331 : Card gx false := ⟨Group278.side21331,Group278.side21331_sound⟩
def t21332 : Card gx false := ⟨Group278.side21332,Group278.side21332_sound⟩
def t21333 : Card gx false := ⟨Group278.side21333,Group278.side21333_sound⟩
def t21336 : Card gx false := ⟨Group278.side21336,Group278.side21336_sound⟩
def t21337 : Card gx false := ⟨Group278.side21337,Group278.side21337_sound⟩
def t21334 : Card gx false := ⟨Group278.side21334,Group278.side21334_sound⟩
def t21335 : Card gx false := ⟨Group278.side21335,Group278.side21335_sound⟩
def t25680 : Card gx false := ⟨Group320.side25680,Group320.side25680_sound⟩
def t25681 : Card gx false := ⟨Group320.side25681,Group320.side25681_sound⟩
def t21338 : Card gx false := ⟨Group278.side21338,Group278.side21338_sound⟩
def t21339 : Card gx false := ⟨Group278.side21339,Group278.side21339_sound⟩
def t25682 : Card gx false := ⟨Group320.side25682,Group320.side25682_sound⟩
def t25683 : Card gx false := ⟨Group320.side25683,Group320.side25683_sound⟩
def t25684 : Card gx false := ⟨Group320.side25684,Group320.side25684_sound⟩
def t25685 : Card gx false := ⟨Group320.side25685,Group320.side25685_sound⟩
def t25686 : Card gx false := ⟨Group320.side25686,Group320.side25686_sound⟩
def t25687 : Card gx false := ⟨Group320.side25687,Group320.side25687_sound⟩
def t21340 : Card gx false := ⟨Group278.side21340,Group278.side21340_sound⟩
def t21341 : Card gx false := ⟨Group278.side21341,Group278.side21341_sound⟩
def t21342 : Card gx false := ⟨Group278.side21342,Group278.side21342_sound⟩
def t21343 : Card gx false := ⟨Group278.side21343,Group278.side21343_sound⟩
def t21350 : Card gx false := ⟨Group278.side21350,Group278.side21350_sound⟩
def t21351 : Card gx false := ⟨Group278.side21351,Group278.side21351_sound⟩
def t21346 : Card gx false := ⟨Group278.side21346,Group278.side21346_sound⟩
def t21347 : Card gx false := ⟨Group278.side21347,Group278.side21347_sound⟩
def t21348 : Card gx false := ⟨Group278.side21348,Group278.side21348_sound⟩
def t25688 : Card gx false := ⟨Group320.side25688,Group320.side25688_sound⟩
def t25689 : Card gx false := ⟨Group320.side25689,Group320.side25689_sound⟩
def t25690 : Card gx false := ⟨Group320.side25690,Group320.side25690_sound⟩
def t25691 : Card gx false := ⟨Group320.side25691,Group320.side25691_sound⟩
def t25692 : Card gx false := ⟨Group320.side25692,Group320.side25692_sound⟩
def t25693 : Card gx false := ⟨Group320.side25693,Group320.side25693_sound⟩
def t25694 : Card gx false := ⟨Group320.side25694,Group320.side25694_sound⟩
def t25695 : Card gx false := ⟨Group320.side25695,Group320.side25695_sound⟩
def t25696 : Card gx false := ⟨Group320.side25696,Group320.side25696_sound⟩
def t25697 : Card gx false := ⟨Group320.side25697,Group320.side25697_sound⟩
def t25698 : Card gx false := ⟨Group320.side25698,Group320.side25698_sound⟩
def t25699 : Card gx false := ⟨Group320.side25699,Group320.side25699_sound⟩
def t21352 : Card gx false := ⟨Group278.side21352,Group278.side21352_sound⟩
def t21353 : Card gx false := ⟨Group278.side21353,Group278.side21353_sound⟩
def t21354 : Card gx false := ⟨Group278.side21354,Group278.side21354_sound⟩
def t25700 : Card gx false := ⟨Group320.side25700,Group320.side25700_sound⟩
def t25701 : Card gx false := ⟨Group320.side25701,Group320.side25701_sound⟩
def t25702 : Card gx false := ⟨Group320.side25702,Group320.side25702_sound⟩
def t25703 : Card gx false := ⟨Group320.side25703,Group320.side25703_sound⟩
def t25704 : Card gx false := ⟨Group320.side25704,Group320.side25704_sound⟩
def t25705 : Card gx false := ⟨Group320.side25705,Group320.side25705_sound⟩
def t25706 : Card gx false := ⟨Group320.side25706,Group320.side25706_sound⟩
def t25707 : Card gx false := ⟨Group320.side25707,Group320.side25707_sound⟩
def t25708 : Card gx false := ⟨Group320.side25708,Group320.side25708_sound⟩
def t25709 : Card gx false := ⟨Group320.side25709,Group320.side25709_sound⟩
def t25710 : Card gx false := ⟨Group320.side25710,Group320.side25710_sound⟩
def t25711 : Card gx false := ⟨Group320.side25711,Group320.side25711_sound⟩
def t25712 : Card gx false := ⟨Group320.side25712,Group320.side25712_sound⟩
def t25713 : Card gx false := ⟨Group320.side25713,Group320.side25713_sound⟩
def t25714 : Card gx false := ⟨Group320.side25714,Group320.side25714_sound⟩
def t25715 : Card gx false := ⟨Group320.side25715,Group320.side25715_sound⟩
def t21356 : Card gx false := ⟨Group278.side21356,Group278.side21356_sound⟩
def t21357 : Card gx false := ⟨Group278.side21357,Group278.side21357_sound⟩
def t25716 : Card gx false := ⟨Group320.side25716,Group320.side25716_sound⟩
def t25717 : Card gx false := ⟨Group320.side25717,Group320.side25717_sound⟩
def t21358 : Card gx false := ⟨Group278.side21358,Group278.side21358_sound⟩
def t21359 : Card gx false := ⟨Group278.side21359,Group278.side21359_sound⟩
def t21360 : Card gx false := ⟨Group278.side21360,Group278.side21360_sound⟩
def t21361 : Card gx false := ⟨Group278.side21361,Group278.side21361_sound⟩
def t25285 : Card gy true := ⟨Group316.side25285,Group316.side25285_sound⟩
def t21363 : Card gx false := ⟨Group278.side21363,Group278.side21363_sound⟩
def t21364 : Card gx false := ⟨Group278.side21364,Group278.side21364_sound⟩
def t25287 : Card gy true := ⟨Group316.side25287,Group316.side25287_sound⟩
def t21366 : Card gx false := ⟨Group278.side21366,Group278.side21366_sound⟩
def t21367 : Card gx false := ⟨Group278.side21367,Group278.side21367_sound⟩
def t25718 : Card gx false := ⟨Group320.side25718,Group320.side25718_sound⟩
def t25719 : Card gx false := ⟨Group320.side25719,Group320.side25719_sound⟩
def t21369 : Card gx false := ⟨Group278.side21369,Group278.side21369_sound⟩
def t21370 : Card gx false := ⟨Group278.side21370,Group278.side21370_sound⟩
def t21371 : Card gx false := ⟨Group278.side21371,Group278.side21371_sound⟩
def t21372 : Card gx false := ⟨Group278.side21372,Group278.side21372_sound⟩
def t21373 : Card gx false := ⟨Group278.side21373,Group278.side21373_sound⟩
def t21374 : Card gx false := ⟨Group278.side21374,Group278.side21374_sound⟩
def t21377 : Card gx false := ⟨Group278.side21377,Group278.side21377_sound⟩
def t21378 : Card gx false := ⟨Group278.side21378,Group278.side21378_sound⟩
def t21379 : Card gx false := ⟨Group278.side21379,Group278.side21379_sound⟩
def t21380 : Card gx false := ⟨Group278.side21380,Group278.side21380_sound⟩
def t21381 : Card gx false := ⟨Group278.side21381,Group278.side21381_sound⟩
def t21382 : Card gx false := ⟨Group278.side21382,Group278.side21382_sound⟩
def t21383 : Card gx false := ⟨Group278.side21383,Group278.side21383_sound⟩
def t25305 : Card gy true := ⟨Group316.side25305,Group316.side25305_sound⟩
def t25306 : Card gy true := ⟨Group316.side25306,Group316.side25306_sound⟩
def t25307 : Card gy true := ⟨Group316.side25307,Group316.side25307_sound⟩
def t25308 : Card gy true := ⟨Group316.side25308,Group316.side25308_sound⟩
def t21394 : Card gx false := ⟨Group278.side21394,Group278.side21394_sound⟩
def t21395 : Card gx false := ⟨Group278.side21395,Group278.side21395_sound⟩
def t21396 : Card gx false := ⟨Group278.side21396,Group278.side21396_sound⟩
def t21397 : Card gx false := ⟨Group278.side21397,Group278.side21397_sound⟩
def t21398 : Card gx false := ⟨Group278.side21398,Group278.side21398_sound⟩
def t21399 : Card gx false := ⟨Group278.side21399,Group278.side21399_sound⟩
def t25311 : Card gy true := ⟨Group316.side25311,Group316.side25311_sound⟩
def t25312 : Card gy true := ⟨Group316.side25312,Group316.side25312_sound⟩
def t25313 : Card gy true := ⟨Group316.side25313,Group316.side25313_sound⟩
def t25314 : Card gy true := ⟨Group316.side25314,Group316.side25314_sound⟩
def t21402 : Card gx false := ⟨Group278.side21402,Group278.side21402_sound⟩
def t21403 : Card gx false := ⟨Group279.side21403,Group279.side21403_sound⟩
def t21390 : Card gx false := ⟨Group278.side21390,Group278.side21390_sound⟩
def t21391 : Card gx false := ⟨Group278.side21391,Group278.side21391_sound⟩
def t21384 : Card gx false := ⟨Group278.side21384,Group278.side21384_sound⟩
def t21385 : Card gx false := ⟨Group278.side21385,Group278.side21385_sound⟩
def t25317 : Card gy true := ⟨Group316.side25317,Group316.side25317_sound⟩
def t25318 : Card gy true := ⟨Group316.side25318,Group316.side25318_sound⟩
def t25720 : Card gy true := ⟨Group320.side25720,Group320.side25720_sound⟩
def t25721 : Card gy true := ⟨Group320.side25721,Group320.side25721_sound⟩
def t25513 : Card gy true := ⟨Group318.side25513,Group318.side25513_sound⟩
def t25514 : Card gy true := ⟨Group318.side25514,Group318.side25514_sound⟩
def t25327 : Card gy true := ⟨Group316.side25327,Group316.side25327_sound⟩
def t25328 : Card gy true := ⟨Group316.side25328,Group316.side25328_sound⟩
def t21404 : Card gx false := ⟨Group279.side21404,Group279.side21404_sound⟩
def t21405 : Card gx false := ⟨Group279.side21405,Group279.side21405_sound⟩
def t25722 : Card gx false := ⟨Group320.side25722,Group320.side25722_sound⟩
def t25723 : Card gx false := ⟨Group320.side25723,Group320.side25723_sound⟩
def t25724 : Card gx false := ⟨Group320.side25724,Group320.side25724_sound⟩
def t25725 : Card gx false := ⟨Group320.side25725,Group320.side25725_sound⟩
def t25726 : Card gx false := ⟨Group320.side25726,Group320.side25726_sound⟩
def t25727 : Card gx false := ⟨Group320.side25727,Group320.side25727_sound⟩
def t25728 : Card gy true := ⟨Group320.side25728,Group320.side25728_sound⟩
def t25729 : Card gy true := ⟨Group320.side25729,Group320.side25729_sound⟩
def t21406 : Card gx false := ⟨Group279.side21406,Group279.side21406_sound⟩
def t21407 : Card gx false := ⟨Group279.side21407,Group279.side21407_sound⟩
def t25730 : Card gx false := ⟨Group320.side25730,Group320.side25730_sound⟩
def t25731 : Card gx false := ⟨Group320.side25731,Group320.side25731_sound⟩
def t25732 : Card gx false := ⟨Group320.side25732,Group320.side25732_sound⟩
def t25733 : Card gx false := ⟨Group320.side25733,Group320.side25733_sound⟩
def t25734 : Card gx false := ⟨Group321.side25734,Group321.side25734_sound⟩
def t25735 : Card gx false := ⟨Group321.side25735,Group321.side25735_sound⟩
def t21408 : Card gx false := ⟨Group279.side21408,Group279.side21408_sound⟩
def t21409 : Card gx false := ⟨Group279.side21409,Group279.side21409_sound⟩
def t21410 : Card gx false := ⟨Group279.side21410,Group279.side21410_sound⟩
def t21411 : Card gx false := ⟨Group279.side21411,Group279.side21411_sound⟩
def t21412 : Card gx false := ⟨Group279.side21412,Group279.side21412_sound⟩
def t21413 : Card gx false := ⟨Group279.side21413,Group279.side21413_sound⟩
def t21433 : Card gx false := ⟨Group279.side21433,Group279.side21433_sound⟩
def t21434 : Card gx false := ⟨Group279.side21434,Group279.side21434_sound⟩
def t21414 : Card gx false := ⟨Group279.side21414,Group279.side21414_sound⟩
def t21415 : Card gx false := ⟨Group279.side21415,Group279.side21415_sound⟩
def t21416 : Card gx false := ⟨Group279.side21416,Group279.side21416_sound⟩
def t21417 : Card gx false := ⟨Group279.side21417,Group279.side21417_sound⟩
def t21418 : Card gx false := ⟨Group279.side21418,Group279.side21418_sound⟩
def t21419 : Card gx false := ⟨Group279.side21419,Group279.side21419_sound⟩
def t21420 : Card gx false := ⟨Group279.side21420,Group279.side21420_sound⟩
def t21421 : Card gx false := ⟨Group279.side21421,Group279.side21421_sound⟩
def t21422 : Card gx false := ⟨Group279.side21422,Group279.side21422_sound⟩
def t21423 : Card gx false := ⟨Group279.side21423,Group279.side21423_sound⟩
def t21424 : Card gx false := ⟨Group279.side21424,Group279.side21424_sound⟩
def t21425 : Card gx false := ⟨Group279.side21425,Group279.side21425_sound⟩
def t25403 : Card gy true := ⟨Group317.side25403,Group317.side25403_sound⟩
def t25404 : Card gy true := ⟨Group317.side25404,Group317.side25404_sound⟩
def t21426 : Card gx false := ⟨Group279.side21426,Group279.side21426_sound⟩
def t21427 : Card gx false := ⟨Group279.side21427,Group279.side21427_sound⟩
def t21428 : Card gx false := ⟨Group279.side21428,Group279.side21428_sound⟩
def t21429 : Card gx false := ⟨Group279.side21429,Group279.side21429_sound⟩
def t21430 : Card gx false := ⟨Group279.side21430,Group279.side21430_sound⟩
def t21431 : Card gx false := ⟨Group279.side21431,Group279.side21431_sound⟩
def t21432 : Card gx false := ⟨Group279.side21432,Group279.side21432_sound⟩
def t25736 : Card gy true := ⟨Group321.side25736,Group321.side25736_sound⟩
def t25737 : Card gy true := ⟨Group321.side25737,Group321.side25737_sound⟩
def t21447 : Card gx false := ⟨Group279.side21447,Group279.side21447_sound⟩
def t21448 : Card gx false := ⟨Group279.side21448,Group279.side21448_sound⟩
def t21439 : Card gx false := ⟨Group279.side21439,Group279.side21439_sound⟩
def t21440 : Card gx false := ⟨Group279.side21440,Group279.side21440_sound⟩
def t21437 : Card gx false := ⟨Group279.side21437,Group279.side21437_sound⟩
def t21438 : Card gx false := ⟨Group279.side21438,Group279.side21438_sound⟩
def t21445 : Card gx false := ⟨Group279.side21445,Group279.side21445_sound⟩
def t21446 : Card gx false := ⟨Group279.side21446,Group279.side21446_sound⟩
def t21736 : Card gx false := ⟨Group283.side21736,Group283.side21736_sound⟩
def t21737 : Card gx false := ⟨Group283.side21737,Group283.side21737_sound⟩
def t21738 : Card gx false := ⟨Group283.side21738,Group283.side21738_sound⟩
def t21739 : Card gx false := ⟨Group283.side21739,Group283.side21739_sound⟩
def t21435 : Card gx false := ⟨Group279.side21435,Group279.side21435_sound⟩
def t21436 : Card gx false := ⟨Group279.side21436,Group279.side21436_sound⟩
def t25738 : Card gx false := ⟨Group321.side25738,Group321.side25738_sound⟩
def t25739 : Card gx false := ⟨Group321.side25739,Group321.side25739_sound⟩
def t21734 : Card gx false := ⟨Group282.side21734,Group282.side21734_sound⟩
def t21735 : Card gx false := ⟨Group283.side21735,Group283.side21735_sound⟩
def t21441 : Card gx false := ⟨Group279.side21441,Group279.side21441_sound⟩
def t21442 : Card gx false := ⟨Group279.side21442,Group279.side21442_sound⟩
def t21443 : Card gx false := ⟨Group279.side21443,Group279.side21443_sound⟩
def t21444 : Card gx false := ⟨Group279.side21444,Group279.side21444_sound⟩
def t25740 : Card gx false := ⟨Group321.side25740,Group321.side25740_sound⟩
def t25741 : Card gx false := ⟨Group321.side25741,Group321.side25741_sound⟩
def t25742 : Card gx false := ⟨Group321.side25742,Group321.side25742_sound⟩
def t25743 : Card gx false := ⟨Group321.side25743,Group321.side25743_sound⟩
def t25744 : Card gx false := ⟨Group321.side25744,Group321.side25744_sound⟩
def t25745 : Card gx false := ⟨Group321.side25745,Group321.side25745_sound⟩
def t25746 : Card gx false := ⟨Group321.side25746,Group321.side25746_sound⟩
def t25747 : Card gx false := ⟨Group321.side25747,Group321.side25747_sound⟩
def t25748 : Card gx false := ⟨Group321.side25748,Group321.side25748_sound⟩
def t25749 : Card gx false := ⟨Group321.side25749,Group321.side25749_sound⟩
def t25750 : Card gx false := ⟨Group321.side25750,Group321.side25750_sound⟩
def t25751 : Card gx false := ⟨Group321.side25751,Group321.side25751_sound⟩
def t25752 : Card gy true := ⟨Group321.side25752,Group321.side25752_sound⟩
def t25753 : Card gy true := ⟨Group321.side25753,Group321.side25753_sound⟩
def t25754 : Card gx false := ⟨Group321.side25754,Group321.side25754_sound⟩
def t25755 : Card gx false := ⟨Group321.side25755,Group321.side25755_sound⟩
def t25756 : Card gx false := ⟨Group321.side25756,Group321.side25756_sound⟩
def t25757 : Card gx false := ⟨Group321.side25757,Group321.side25757_sound⟩
def t25758 : Card gx false := ⟨Group321.side25758,Group321.side25758_sound⟩
def t25759 : Card gx false := ⟨Group321.side25759,Group321.side25759_sound⟩
def t25760 : Card gx false := ⟨Group321.side25760,Group321.side25760_sound⟩
def t25761 : Card gx false := ⟨Group321.side25761,Group321.side25761_sound⟩
def t25762 : Card gx false := ⟨Group321.side25762,Group321.side25762_sound⟩
def t25763 : Card gx false := ⟨Group321.side25763,Group321.side25763_sound⟩
def t21449 : Card gx false := ⟨Group279.side21449,Group279.side21449_sound⟩
def t21450 : Card gx false := ⟨Group279.side21450,Group279.side21450_sound⟩
def t21451 : Card gx false := ⟨Group279.side21451,Group279.side21451_sound⟩
def t21452 : Card gx false := ⟨Group279.side21452,Group279.side21452_sound⟩
def t25764 : Card gx false := ⟨Group321.side25764,Group321.side25764_sound⟩
def t25765 : Card gx false := ⟨Group321.side25765,Group321.side25765_sound⟩
def t25766 : Card gx false := ⟨Group321.side25766,Group321.side25766_sound⟩
def t25767 : Card gx false := ⟨Group321.side25767,Group321.side25767_sound⟩
def t25768 : Card gx false := ⟨Group321.side25768,Group321.side25768_sound⟩
def t25769 : Card gx false := ⟨Group321.side25769,Group321.side25769_sound⟩
def t25770 : Card gx false := ⟨Group321.side25770,Group321.side25770_sound⟩
def t25771 : Card gx false := ⟨Group321.side25771,Group321.side25771_sound⟩
def t25772 : Card gx false := ⟨Group321.side25772,Group321.side25772_sound⟩
def t25773 : Card gy true := ⟨Group321.side25773,Group321.side25773_sound⟩
def t25774 : Card gx false := ⟨Group321.side25774,Group321.side25774_sound⟩
def t25775 : Card gx false := ⟨Group321.side25775,Group321.side25775_sound⟩
def t25776 : Card gx false := ⟨Group321.side25776,Group321.side25776_sound⟩
def t25777 : Card gx false := ⟨Group321.side25777,Group321.side25777_sound⟩
def t25778 : Card gx false := ⟨Group321.side25778,Group321.side25778_sound⟩
def t25779 : Card gx false := ⟨Group321.side25779,Group321.side25779_sound⟩
def t25780 : Card gx false := ⟨Group321.side25780,Group321.side25780_sound⟩
def t25781 : Card gx false := ⟨Group321.side25781,Group321.side25781_sound⟩
def t25782 : Card gx false := ⟨Group321.side25782,Group321.side25782_sound⟩
def t25783 : Card gx false := ⟨Group321.side25783,Group321.side25783_sound⟩
def t25784 : Card gx false := ⟨Group321.side25784,Group321.side25784_sound⟩
def t25785 : Card gx false := ⟨Group321.side25785,Group321.side25785_sound⟩
def t21453 : Card gx false := ⟨Group279.side21453,Group279.side21453_sound⟩
def t25786 : Card gx false := ⟨Group321.side25786,Group321.side25786_sound⟩
def t25787 : Card gx false := ⟨Group321.side25787,Group321.side25787_sound⟩
def t25788 : Card gx false := ⟨Group321.side25788,Group321.side25788_sound⟩
def t25789 : Card gx false := ⟨Group321.side25789,Group321.side25789_sound⟩
def t25790 : Card gy true := ⟨Group321.side25790,Group321.side25790_sound⟩
def t25791 : Card gy true := ⟨Group321.side25791,Group321.side25791_sound⟩
def t25792 : Card gy true := ⟨Group321.side25792,Group321.side25792_sound⟩
def t21467 : Card gx false := ⟨Group280.side21467,Group280.side21467_sound⟩
def t21468 : Card gx false := ⟨Group280.side21468,Group280.side21468_sound⟩
def t21465 : Card gx false := ⟨Group279.side21465,Group279.side21465_sound⟩
def t21466 : Card gx false := ⟨Group280.side21466,Group280.side21466_sound⟩
def t25793 : Card gy true := ⟨Group321.side25793,Group321.side25793_sound⟩
def t25794 : Card gy true := ⟨Group322.side25794,Group322.side25794_sound⟩
def t25795 : Card gx false := ⟨Group322.side25795,Group322.side25795_sound⟩
def t25796 : Card gx false := ⟨Group322.side25796,Group322.side25796_sound⟩
def t21475 : Card gx false := ⟨Group280.side21475,Group280.side21475_sound⟩
def t21476 : Card gx false := ⟨Group280.side21476,Group280.side21476_sound⟩
def t21460 : Card gx false := ⟨Group279.side21460,Group279.side21460_sound⟩
def t21461 : Card gx false := ⟨Group279.side21461,Group279.side21461_sound⟩
def t25797 : Card gx false := ⟨Group322.side25797,Group322.side25797_sound⟩
def t25798 : Card gx false := ⟨Group322.side25798,Group322.side25798_sound⟩
def t21742 : Card gx false := ⟨Group283.side21742,Group283.side21742_sound⟩
def t21743 : Card gx false := ⟨Group283.side21743,Group283.side21743_sound⟩
def t21744 : Card gx false := ⟨Group283.side21744,Group283.side21744_sound⟩
def t21746 : Card gx false := ⟨Group283.side21746,Group283.side21746_sound⟩
def t21745 : Card gx false := ⟨Group283.side21745,Group283.side21745_sound⟩
def t21747 : Card gx false := ⟨Group283.side21747,Group283.side21747_sound⟩
def t21471 : Card gx false := ⟨Group280.side21471,Group280.side21471_sound⟩
def t25799 : Card gx false := ⟨Group322.side25799,Group322.side25799_sound⟩
def t25800 : Card gx false := ⟨Group322.side25800,Group322.side25800_sound⟩
def t25801 : Card gy true := ⟨Group322.side25801,Group322.side25801_sound⟩
def t25802 : Card gy true := ⟨Group322.side25802,Group322.side25802_sound⟩
def t25803 : Card gx false := ⟨Group322.side25803,Group322.side25803_sound⟩
def t25804 : Card gx false := ⟨Group322.side25804,Group322.side25804_sound⟩
def t25805 : Card gx false := ⟨Group322.side25805,Group322.side25805_sound⟩
def t25806 : Card gx false := ⟨Group322.side25806,Group322.side25806_sound⟩
def t25807 : Card gx false := ⟨Group322.side25807,Group322.side25807_sound⟩
def t25808 : Card gx false := ⟨Group322.side25808,Group322.side25808_sound⟩
def t25809 : Card gx false := ⟨Group322.side25809,Group322.side25809_sound⟩
def t25810 : Card gx false := ⟨Group322.side25810,Group322.side25810_sound⟩
def t25811 : Card gx false := ⟨Group322.side25811,Group322.side25811_sound⟩
def t25812 : Card gx false := ⟨Group322.side25812,Group322.side25812_sound⟩
def t25813 : Card gx false := ⟨Group322.side25813,Group322.side25813_sound⟩
def t25814 : Card gx false := ⟨Group322.side25814,Group322.side25814_sound⟩
def t21478 : Card gx false := ⟨Group280.side21478,Group280.side21478_sound⟩
def t25815 : Card gx false := ⟨Group322.side25815,Group322.side25815_sound⟩
def t25816 : Card gx false := ⟨Group322.side25816,Group322.side25816_sound⟩
def t25817 : Card gx false := ⟨Group322.side25817,Group322.side25817_sound⟩
def t21479 : Card gx false := ⟨Group280.side21479,Group280.side21479_sound⟩
def t21480 : Card gx false := ⟨Group280.side21480,Group280.side21480_sound⟩
def t21481 : Card gx false := ⟨Group280.side21481,Group280.side21481_sound⟩
def t21482 : Card gx false := ⟨Group280.side21482,Group280.side21482_sound⟩
def t21483 : Card gx false := ⟨Group280.side21483,Group280.side21483_sound⟩
def t21484 : Card gx false := ⟨Group280.side21484,Group280.side21484_sound⟩
def t21485 : Card gx false := ⟨Group280.side21485,Group280.side21485_sound⟩
def t21486 : Card gx false := ⟨Group280.side21486,Group280.side21486_sound⟩
def t21487 : Card gx false := ⟨Group280.side21487,Group280.side21487_sound⟩
def t21488 : Card gx false := ⟨Group280.side21488,Group280.side21488_sound⟩
def t25378 : Card gy true := ⟨Group317.side25378,Group317.side25378_sound⟩
def t25379 : Card gy true := ⟨Group317.side25379,Group317.side25379_sound⟩
def t21766 : Card gx false := ⟨Group283.side21766,Group283.side21766_sound⟩
def t21767 : Card gx false := ⟨Group283.side21767,Group283.side21767_sound⟩
def t21491 : Card gx false := ⟨Group280.side21491,Group280.side21491_sound⟩
def t21492 : Card gx false := ⟨Group280.side21492,Group280.side21492_sound⟩
def t21493 : Card gx false := ⟨Group280.side21493,Group280.side21493_sound⟩
def t25818 : Card gx false := ⟨Group322.side25818,Group322.side25818_sound⟩
def t25819 : Card gx false := ⟨Group322.side25819,Group322.side25819_sound⟩
def t25820 : Card gx false := ⟨Group322.side25820,Group322.side25820_sound⟩
def t25821 : Card gx false := ⟨Group322.side25821,Group322.side25821_sound⟩
def t21494 : Card gx false := ⟨Group280.side21494,Group280.side21494_sound⟩
def t21635 : Card gx false := ⟨Group282.side21635,Group282.side21635_sound⟩
def t21636 : Card gx false := ⟨Group282.side21636,Group282.side21636_sound⟩
def t21501 : Card gx false := ⟨Group280.side21501,Group280.side21501_sound⟩
def t21502 : Card gx false := ⟨Group280.side21502,Group280.side21502_sound⟩
def t21503 : Card gx false := ⟨Group280.side21503,Group280.side21503_sound⟩
def t21504 : Card gx false := ⟨Group280.side21504,Group280.side21504_sound⟩
def t21505 : Card gx false := ⟨Group280.side21505,Group280.side21505_sound⟩
def t25421 : Card gy true := ⟨Group317.side25421,Group317.side25421_sound⟩
def t25422 : Card gy true := ⟨Group317.side25422,Group317.side25422_sound⟩
def t25380 : Card gy true := ⟨Group317.side25380,Group317.side25380_sound⟩
def t25381 : Card gy true := ⟨Group317.side25381,Group317.side25381_sound⟩
def t21508 : Card gx false := ⟨Group280.side21508,Group280.side21508_sound⟩
def t21510 : Card gx false := ⟨Group280.side21510,Group280.side21510_sound⟩
def t21511 : Card gx false := ⟨Group280.side21511,Group280.side21511_sound⟩
def t21512 : Card gx false := ⟨Group280.side21512,Group280.side21512_sound⟩
def t21513 : Card gx false := ⟨Group280.side21513,Group280.side21513_sound⟩
def t21514 : Card gx false := ⟨Group280.side21514,Group280.side21514_sound⟩
def t21515 : Card gx false := ⟨Group280.side21515,Group280.side21515_sound⟩
def t21516 : Card gx false := ⟨Group280.side21516,Group280.side21516_sound⟩
def t25407 : Card gy true := ⟨Group317.side25407,Group317.side25407_sound⟩
def t25408 : Card gy true := ⟨Group317.side25408,Group317.side25408_sound⟩
def t21519 : Card gx false := ⟨Group280.side21519,Group280.side21519_sound⟩
def t21520 : Card gx false := ⟨Group280.side21520,Group280.side21520_sound⟩
def t25375 : Card gy true := ⟨Group317.side25375,Group317.side25375_sound⟩
def t25376 : Card gy true := ⟨Group317.side25376,Group317.side25376_sound⟩
def t21523 : Card gx false := ⟨Group280.side21523,Group280.side21523_sound⟩
def t21524 : Card gx false := ⟨Group280.side21524,Group280.side21524_sound⟩
def t21525 : Card gx false := ⟨Group280.side21525,Group280.side21525_sound⟩
def t21526 : Card gx false := ⟨Group280.side21526,Group280.side21526_sound⟩
def t21527 : Card gx false := ⟨Group280.side21527,Group280.side21527_sound⟩
def t21538 : Card gx false := ⟨Group281.side21538,Group281.side21538_sound⟩
def t21539 : Card gx false := ⟨Group281.side21539,Group281.side21539_sound⟩
def t21528 : Card gx false := ⟨Group280.side21528,Group280.side21528_sound⟩
def t21529 : Card gx false := ⟨Group280.side21529,Group280.side21529_sound⟩
def t21532 : Card gx false := ⟨Group281.side21532,Group281.side21532_sound⟩
def t21540 : Card gx false := ⟨Group281.side21540,Group281.side21540_sound⟩
def t25395 : Card gy true := ⟨Group317.side25395,Group317.side25395_sound⟩
def t25396 : Card gy true := ⟨Group317.side25396,Group317.side25396_sound⟩
def t25822 : Card gx false := ⟨Group322.side25822,Group322.side25822_sound⟩
def t25823 : Card gx false := ⟨Group322.side25823,Group322.side25823_sound⟩
def t25400 : Card gy true := ⟨Group317.side25400,Group317.side25400_sound⟩
def t25401 : Card gy true := ⟨Group317.side25401,Group317.side25401_sound⟩
def t25397 : Card gy true := ⟨Group317.side25397,Group317.side25397_sound⟩
def t25398 : Card gy true := ⟨Group317.side25398,Group317.side25398_sound⟩
def t21554 : Card gx false := ⟨Group281.side21554,Group281.side21554_sound⟩
def t21555 : Card gx false := ⟨Group281.side21555,Group281.side21555_sound⟩
def t21549 : Card gx false := ⟨Group281.side21549,Group281.side21549_sound⟩
def t21550 : Card gx false := ⟨Group281.side21550,Group281.side21550_sound⟩
def t21551 : Card gx false := ⟨Group281.side21551,Group281.side21551_sound⟩
def t21601 : Card gx false := ⟨Group281.side21601,Group281.side21601_sound⟩
def t21547 : Card gx false := ⟨Group281.side21547,Group281.side21547_sound⟩
def t21548 : Card gx false := ⟨Group281.side21548,Group281.side21548_sound⟩
def t21556 : Card gx false := ⟨Group281.side21556,Group281.side21556_sound⟩
def t21557 : Card gx false := ⟨Group281.side21557,Group281.side21557_sound⟩
def t21583 : Card gx false := ⟨Group281.side21583,Group281.side21583_sound⟩
def t21602 : Card gx false := ⟨Group281.side21602,Group281.side21602_sound⟩
def t21568 : Card gx false := ⟨Group281.side21568,Group281.side21568_sound⟩
def t21582 : Card gx false := ⟨Group281.side21582,Group281.side21582_sound⟩
def t21575 : Card gx false := ⟨Group281.side21575,Group281.side21575_sound⟩
def t21576 : Card gx false := ⟨Group281.side21576,Group281.side21576_sound⟩
def t21588 : Card gx false := ⟨Group281.side21588,Group281.side21588_sound⟩
def t21581 : Card gx false := ⟨Group281.side21581,Group281.side21581_sound⟩
def t21589 : Card gx false := ⟨Group281.side21589,Group281.side21589_sound⟩
def t21590 : Card gx false := ⟨Group281.side21590,Group281.side21590_sound⟩
def t25491 : Card gy true := ⟨Group318.side25491,Group318.side25491_sound⟩
def t25492 : Card gy true := ⟨Group318.side25492,Group318.side25492_sound⟩
def t21648 : Card gx false := ⟨Group282.side21648,Group282.side21648_sound⟩
def t25494 : Card gy true := ⟨Group318.side25494,Group318.side25494_sound⟩
def t25495 : Card gy true := ⟨Group318.side25495,Group318.side25495_sound⟩
def t25413 : Card gy true := ⟨Group317.side25413,Group317.side25413_sound⟩
def t25414 : Card gy true := ⟨Group317.side25414,Group317.side25414_sound⟩
def t25415 : Card gy true := ⟨Group317.side25415,Group317.side25415_sound⟩
def t25416 : Card gy true := ⟨Group317.side25416,Group317.side25416_sound⟩
def t21659 : Card gx false := ⟨Group282.side21659,Group282.side21659_sound⟩
def t21603 : Card gx false := ⟨Group281.side21603,Group281.side21603_sound⟩
def t21604 : Card gx false := ⟨Group281.side21604,Group281.side21604_sound⟩
def t21605 : Card gx false := ⟨Group281.side21605,Group281.side21605_sound⟩
def t21606 : Card gx false := ⟨Group281.side21606,Group281.side21606_sound⟩
def t21615 : Card gx false := ⟨Group281.side21615,Group281.side21615_sound⟩
def t21616 : Card gx false := ⟨Group281.side21616,Group281.side21616_sound⟩
def t21617 : Card gx false := ⟨Group281.side21617,Group281.side21617_sound⟩
def t21618 : Card gx false := ⟨Group281.side21618,Group281.side21618_sound⟩
def t21619 : Card gx false := ⟨Group281.side21619,Group281.side21619_sound⟩
def t21772 : Card gx false := ⟨Group283.side21772,Group283.side21772_sound⟩
def t21620 : Card gx false := ⟨Group281.side21620,Group281.side21620_sound⟩
def t21621 : Card gx false := ⟨Group281.side21621,Group281.side21621_sound⟩
def t21622 : Card gx false := ⟨Group281.side21622,Group281.side21622_sound⟩
def t21625 : Card gx false := ⟨Group281.side21625,Group281.side21625_sound⟩
def t21626 : Card gx false := ⟨Group281.side21626,Group281.side21626_sound⟩
def t21627 : Card gx false := ⟨Group281.side21627,Group281.side21627_sound⟩
def t21630 : Card gx false := ⟨Group282.side21630,Group282.side21630_sound⟩
def t21681 : Card gx false := ⟨Group282.side21681,Group282.side21681_sound⟩
def t21631 : Card gx false := ⟨Group282.side21631,Group282.side21631_sound⟩
def t21632 : Card gx false := ⟨Group282.side21632,Group282.side21632_sound⟩
def t21633 : Card gx false := ⟨Group282.side21633,Group282.side21633_sound⟩
def t21634 : Card gx false := ⟨Group282.side21634,Group282.side21634_sound⟩
def t25523 : Card gy true := ⟨Group318.side25523,Group318.side25523_sound⟩
def t25524 : Card gy true := ⟨Group318.side25524,Group318.side25524_sound⟩
def t25531 : Card gy true := ⟨Group318.side25531,Group318.side25531_sound⟩
def t25528 : Card gy true := ⟨Group318.side25528,Group318.side25528_sound⟩
def t25824 : Card gy true := ⟨Group322.side25824,Group322.side25824_sound⟩
def t21667 : Card gx false := ⟨Group282.side21667,Group282.side21667_sound⟩
def t21668 : Card gx false := ⟨Group282.side21668,Group282.side21668_sound⟩
def t25825 : Card gx false := ⟨Group322.side25825,Group322.side25825_sound⟩
def t25826 : Card gx false := ⟨Group322.side25826,Group322.side25826_sound⟩
def t21643 : Card gx false := ⟨Group282.side21643,Group282.side21643_sound⟩
def t21644 : Card gx false := ⟨Group282.side21644,Group282.side21644_sound⟩
def t21645 : Card gx false := ⟨Group282.side21645,Group282.side21645_sound⟩
def t21657 : Card gx false := ⟨Group282.side21657,Group282.side21657_sound⟩
def t21658 : Card gx false := ⟨Group282.side21658,Group282.side21658_sound⟩
def t21660 : Card gx false := ⟨Group282.side21660,Group282.side21660_sound⟩
def t25517 : Card gy true := ⟨Group318.side25517,Group318.side25517_sound⟩
def t25518 : Card gy true := ⟨Group318.side25518,Group318.side25518_sound⟩
def t25534 : Card gy true := ⟨Group318.side25534,Group318.side25534_sound⟩
def t25535 : Card gy true := ⟨Group318.side25535,Group318.side25535_sound⟩
def t25521 : Card gy true := ⟨Group318.side25521,Group318.side25521_sound⟩
def t25522 : Card gy true := ⟨Group318.side25522,Group318.side25522_sound⟩
def t25519 : Card gy true := ⟨Group318.side25519,Group318.side25519_sound⟩
def t25520 : Card gy true := ⟨Group318.side25520,Group318.side25520_sound⟩
def t25827 : Card gx false := ⟨Group322.side25827,Group322.side25827_sound⟩
def t25828 : Card gx false := ⟨Group322.side25828,Group322.side25828_sound⟩
def t25829 : Card gx false := ⟨Group322.side25829,Group322.side25829_sound⟩
def t25830 : Card gx false := ⟨Group322.side25830,Group322.side25830_sound⟩
def t25831 : Card gx false := ⟨Group322.side25831,Group322.side25831_sound⟩
def t25832 : Card gx false := ⟨Group322.side25832,Group322.side25832_sound⟩
def t21768 : Card gx false := ⟨Group283.side21768,Group283.side21768_sound⟩
def t21769 : Card gx false := ⟨Group283.side21769,Group283.side21769_sound⟩
def t25542 : Card gy true := ⟨Group318.side25542,Group318.side25542_sound⟩
def t25543 : Card gy true := ⟨Group318.side25543,Group318.side25543_sound⟩
def t21770 : Card gx false := ⟨Group283.side21770,Group283.side21770_sound⟩
def t21771 : Card gx false := ⟨Group283.side21771,Group283.side21771_sound⟩
def t25833 : Card gx false := ⟨Group322.side25833,Group322.side25833_sound⟩
def t25834 : Card gx false := ⟨Group322.side25834,Group322.side25834_sound⟩
def t25529 : Card gy true := ⟨Group318.side25529,Group318.side25529_sound⟩
def t25530 : Card gy true := ⟨Group318.side25530,Group318.side25530_sound⟩
def t25526 : Card gy true := ⟨Group318.side25526,Group318.side25526_sound⟩
def t25532 : Card gy true := ⟨Group318.side25532,Group318.side25532_sound⟩
def t25527 : Card gy true := ⟨Group318.side25527,Group318.side25527_sound⟩
def t25533 : Card gy true := ⟨Group318.side25533,Group318.side25533_sound⟩
def t21682 : Card gx false := ⟨Group282.side21682,Group282.side21682_sound⟩
def t21683 : Card gx false := ⟨Group282.side21683,Group282.side21683_sound⟩
def t21684 : Card gx false := ⟨Group282.side21684,Group282.side21684_sound⟩
def t21685 : Card gx false := ⟨Group282.side21685,Group282.side21685_sound⟩
def t21686 : Card gx false := ⟨Group282.side21686,Group282.side21686_sound⟩
def t21687 : Card gx false := ⟨Group282.side21687,Group282.side21687_sound⟩
def t21688 : Card gx false := ⟨Group282.side21688,Group282.side21688_sound⟩
def t21689 : Card gx false := ⟨Group282.side21689,Group282.side21689_sound⟩
def t21690 : Card gx false := ⟨Group282.side21690,Group282.side21690_sound⟩
def t21691 : Card gx false := ⟨Group282.side21691,Group282.side21691_sound⟩
def t21692 : Card gx false := ⟨Group282.side21692,Group282.side21692_sound⟩
def t21693 : Card gx false := ⟨Group282.side21693,Group282.side21693_sound⟩
def t21694 : Card gx false := ⟨Group282.side21694,Group282.side21694_sound⟩
def t21695 : Card gx false := ⟨Group282.side21695,Group282.side21695_sound⟩
def t21696 : Card gx false := ⟨Group282.side21696,Group282.side21696_sound⟩
def t21697 : Card gx false := ⟨Group282.side21697,Group282.side21697_sound⟩
def t21698 : Card gx false := ⟨Group282.side21698,Group282.side21698_sound⟩
def t21699 : Card gx false := ⟨Group282.side21699,Group282.side21699_sound⟩
def t21700 : Card gx false := ⟨Group282.side21700,Group282.side21700_sound⟩
def t21773 : Card gx false := ⟨Group283.side21773,Group283.side21773_sound⟩
def t21701 : Card gx false := ⟨Group282.side21701,Group282.side21701_sound⟩
def t21702 : Card gx false := ⟨Group282.side21702,Group282.side21702_sound⟩
def t21703 : Card gx false := ⟨Group282.side21703,Group282.side21703_sound⟩
def t21704 : Card gx false := ⟨Group282.side21704,Group282.side21704_sound⟩
def t21705 : Card gx false := ⟨Group282.side21705,Group282.side21705_sound⟩
def t21706 : Card gx false := ⟨Group282.side21706,Group282.side21706_sound⟩
def t21707 : Card gx false := ⟨Group282.side21707,Group282.side21707_sound⟩
def t21708 : Card gx false := ⟨Group282.side21708,Group282.side21708_sound⟩
def t21709 : Card gx false := ⟨Group282.side21709,Group282.side21709_sound⟩
def t25573 : Card gy true := ⟨Group319.side25573,Group319.side25573_sound⟩
def t25574 : Card gy true := ⟨Group319.side25574,Group319.side25574_sound⟩
def t21712 : Card gx false := ⟨Group282.side21712,Group282.side21712_sound⟩
def t21713 : Card gx false := ⟨Group282.side21713,Group282.side21713_sound⟩
def t25835 : Card gx false := ⟨Group322.side25835,Group322.side25835_sound⟩
def t25836 : Card gx false := ⟨Group322.side25836,Group322.side25836_sound⟩
def t25837 : Card gx false := ⟨Group322.side25837,Group322.side25837_sound⟩
def t25838 : Card gx false := ⟨Group322.side25838,Group322.side25838_sound⟩
def t25839 : Card gy true := ⟨Group322.side25839,Group322.side25839_sound⟩
def t25840 : Card gx false := ⟨Group322.side25840,Group322.side25840_sound⟩
def t25841 : Card gy true := ⟨Group322.side25841,Group322.side25841_sound⟩
def t25842 : Card gx false := ⟨Group322.side25842,Group322.side25842_sound⟩
def t21714 : Card gx false := ⟨Group282.side21714,Group282.side21714_sound⟩
def t21715 : Card gx false := ⟨Group282.side21715,Group282.side21715_sound⟩
def t25843 : Card gx false := ⟨Group322.side25843,Group322.side25843_sound⟩
def t25844 : Card gx false := ⟨Group322.side25844,Group322.side25844_sound⟩
def t25845 : Card gx false := ⟨Group322.side25845,Group322.side25845_sound⟩
def t25846 : Card gx false := ⟨Group322.side25846,Group322.side25846_sound⟩
def t25847 : Card gx false := ⟨Group322.side25847,Group322.side25847_sound⟩
def t25848 : Card gx false := ⟨Group322.side25848,Group322.side25848_sound⟩
def t25849 : Card gx false := ⟨Group322.side25849,Group322.side25849_sound⟩
def t25850 : Card gx false := ⟨Group322.side25850,Group322.side25850_sound⟩
def t25851 : Card gx false := ⟨Group322.side25851,Group322.side25851_sound⟩
def t25852 : Card gx false := ⟨Group322.side25852,Group322.side25852_sound⟩
def t25853 : Card gx false := ⟨Group322.side25853,Group322.side25853_sound⟩
def t25854 : Card gx false := ⟨Group322.side25854,Group322.side25854_sound⟩
def t25855 : Card gx false := ⟨Group322.side25855,Group322.side25855_sound⟩
def t25856 : Card gx false := ⟨Group322.side25856,Group322.side25856_sound⟩
def t25857 : Card gx false := ⟨Group322.side25857,Group322.side25857_sound⟩
def t25858 : Card gx false := ⟨Group322.side25858,Group322.side25858_sound⟩
def t25859 : Card gx false := ⟨Group322.side25859,Group322.side25859_sound⟩
def t25860 : Card gx false := ⟨Group322.side25860,Group322.side25860_sound⟩
def t25861 : Card gx false := ⟨Group322.side25861,Group322.side25861_sound⟩
def t25862 : Card gx false := ⟨Group322.side25862,Group322.side25862_sound⟩
def t25863 : Card gx false := ⟨Group322.side25863,Group322.side25863_sound⟩
def t25864 : Card gx false := ⟨Group322.side25864,Group322.side25864_sound⟩
def t25865 : Card gx false := ⟨Group322.side25865,Group322.side25865_sound⟩
def t25866 : Card gx false := ⟨Group322.side25866,Group322.side25866_sound⟩
def t25867 : Card gx false := ⟨Group322.side25867,Group322.side25867_sound⟩
def t25868 : Card gx false := ⟨Group322.side25868,Group322.side25868_sound⟩
def t25869 : Card gx false := ⟨Group322.side25869,Group322.side25869_sound⟩
def t25870 : Card gx false := ⟨Group322.side25870,Group322.side25870_sound⟩
def t25871 : Card gy true := ⟨Group322.side25871,Group322.side25871_sound⟩
def t25872 : Card gy true := ⟨Group322.side25872,Group322.side25872_sound⟩
def t25873 : Card gx false := ⟨Group322.side25873,Group322.side25873_sound⟩
def t25874 : Card gx false := ⟨Group322.side25874,Group322.side25874_sound⟩
def t25875 : Card gx false := ⟨Group323.side25875,Group323.side25875_sound⟩
def t25876 : Card gx false := ⟨Group323.side25876,Group323.side25876_sound⟩
def t25877 : Card gx false := ⟨Group323.side25877,Group323.side25877_sound⟩
def t25878 : Card gx false := ⟨Group323.side25878,Group323.side25878_sound⟩
def t25879 : Card gx false := ⟨Group323.side25879,Group323.side25879_sound⟩
def t25880 : Card gx false := ⟨Group323.side25880,Group323.side25880_sound⟩
def t25881 : Card gx false := ⟨Group323.side25881,Group323.side25881_sound⟩
def t25882 : Card gx false := ⟨Group323.side25882,Group323.side25882_sound⟩
def t25883 : Card gx false := ⟨Group323.side25883,Group323.side25883_sound⟩
def t25884 : Card gx false := ⟨Group323.side25884,Group323.side25884_sound⟩
def t25885 : Card gx false := ⟨Group323.side25885,Group323.side25885_sound⟩
def t25886 : Card gx false := ⟨Group323.side25886,Group323.side25886_sound⟩
def t25887 : Card gx false := ⟨Group323.side25887,Group323.side25887_sound⟩
def t25888 : Card gx false := ⟨Group323.side25888,Group323.side25888_sound⟩
def t25575 : Card gy true := ⟨Group319.side25575,Group319.side25575_sound⟩
def t25217 : Card gy true := ⟨Group315.side25217,Group315.side25217_sound⟩
def t25889 : Card gx false := ⟨Group323.side25889,Group323.side25889_sound⟩
def t25890 : Card gx false := ⟨Group323.side25890,Group323.side25890_sound⟩
def t25891 : Card gx false := ⟨Group323.side25891,Group323.side25891_sound⟩
def t25892 : Card gx false := ⟨Group323.side25892,Group323.side25892_sound⟩
def t25893 : Card gx false := ⟨Group323.side25893,Group323.side25893_sound⟩
def t25623 : Card gy true := ⟨Group319.side25623,Group319.side25623_sound⟩
def t25624 : Card gy true := ⟨Group319.side25624,Group319.side25624_sound⟩
def t25894 : Card gx false := ⟨Group323.side25894,Group323.side25894_sound⟩
def t25895 : Card gx false := ⟨Group323.side25895,Group323.side25895_sound⟩
def t25896 : Card gx false := ⟨Group323.side25896,Group323.side25896_sound⟩
def t25897 : Card gx false := ⟨Group323.side25897,Group323.side25897_sound⟩
def t25898 : Card gy true := ⟨Group323.side25898,Group323.side25898_sound⟩
def t25899 : Card gy true := ⟨Group323.side25899,Group323.side25899_sound⟩
def t25900 : Card gx false := ⟨Group323.side25900,Group323.side25900_sound⟩
def t25901 : Card gx false := ⟨Group323.side25901,Group323.side25901_sound⟩
def t25902 : Card gx false := ⟨Group323.side25902,Group323.side25902_sound⟩
def t25903 : Card gx false := ⟨Group323.side25903,Group323.side25903_sound⟩
def t25904 : Card gx false := ⟨Group323.side25904,Group323.side25904_sound⟩
def t25905 : Card gx false := ⟨Group323.side25905,Group323.side25905_sound⟩
def t25906 : Card gx false := ⟨Group323.side25906,Group323.side25906_sound⟩
def t25907 : Card gx false := ⟨Group323.side25907,Group323.side25907_sound⟩
def t25908 : Card gx false := ⟨Group323.side25908,Group323.side25908_sound⟩
def t25909 : Card gx false := ⟨Group323.side25909,Group323.side25909_sound⟩
def t25910 : Card gx false := ⟨Group323.side25910,Group323.side25910_sound⟩
def t25911 : Card gx false := ⟨Group323.side25911,Group323.side25911_sound⟩
def t25912 : Card gx false := ⟨Group323.side25912,Group323.side25912_sound⟩
def t25913 : Card gx false := ⟨Group323.side25913,Group323.side25913_sound⟩
def t25914 : Card gx false := ⟨Group323.side25914,Group323.side25914_sound⟩
def t25915 : Card gx false := ⟨Group323.side25915,Group323.side25915_sound⟩
def t25916 : Card gx false := ⟨Group323.side25916,Group323.side25916_sound⟩
def t25917 : Card gx false := ⟨Group323.side25917,Group323.side25917_sound⟩
def t25918 : Card gx false := ⟨Group323.side25918,Group323.side25918_sound⟩
def t25919 : Card gx false := ⟨Group323.side25919,Group323.side25919_sound⟩
def t25920 : Card gx false := ⟨Group323.side25920,Group323.side25920_sound⟩
def t25921 : Card gx false := ⟨Group323.side25921,Group323.side25921_sound⟩
def t25922 : Card gx false := ⟨Group323.side25922,Group323.side25922_sound⟩
def t25923 : Card gx false := ⟨Group323.side25923,Group323.side25923_sound⟩
def t25924 : Card gx false := ⟨Group323.side25924,Group323.side25924_sound⟩
def t25925 : Card gx false := ⟨Group323.side25925,Group323.side25925_sound⟩
def t25926 : Card gx false := ⟨Group323.side25926,Group323.side25926_sound⟩
def t25927 : Card gx false := ⟨Group323.side25927,Group323.side25927_sound⟩
def t25928 : Card gx false := ⟨Group323.side25928,Group323.side25928_sound⟩
def t25929 : Card gx false := ⟨Group323.side25929,Group323.side25929_sound⟩
def t25930 : Card gx false := ⟨Group323.side25930,Group323.side25930_sound⟩
def t25931 : Card gx false := ⟨Group323.side25931,Group323.side25931_sound⟩
def t25932 : Card gx false := ⟨Group323.side25932,Group323.side25932_sound⟩
def t25933 : Card gx false := ⟨Group323.side25933,Group323.side25933_sound⟩
def t25934 : Card gx false := ⟨Group323.side25934,Group323.side25934_sound⟩
def t25935 : Card gx false := ⟨Group323.side25935,Group323.side25935_sound⟩
def t25936 : Card gx false := ⟨Group323.side25936,Group323.side25936_sound⟩
def t25937 : Card gx false := ⟨Group323.side25937,Group323.side25937_sound⟩
def t25938 : Card gx false := ⟨Group323.side25938,Group323.side25938_sound⟩
def t25939 : Card gx false := ⟨Group323.side25939,Group323.side25939_sound⟩
def t25940 : Card gx false := ⟨Group323.side25940,Group323.side25940_sound⟩
def t25941 : Card gx false := ⟨Group323.side25941,Group323.side25941_sound⟩
def t25942 : Card gx false := ⟨Group323.side25942,Group323.side25942_sound⟩
def t25943 : Card gx false := ⟨Group323.side25943,Group323.side25943_sound⟩
def t25944 : Card gx false := ⟨Group323.side25944,Group323.side25944_sound⟩
def t25945 : Card gx false := ⟨Group323.side25945,Group323.side25945_sound⟩
def t25946 : Card gx false := ⟨Group323.side25946,Group323.side25946_sound⟩
def t25947 : Card gx false := ⟨Group323.side25947,Group323.side25947_sound⟩
def t25948 : Card gx false := ⟨Group323.side25948,Group323.side25948_sound⟩
def t25949 : Card gx false := ⟨Group323.side25949,Group323.side25949_sound⟩
def t25950 : Card gx false := ⟨Group323.side25950,Group323.side25950_sound⟩
def t25951 : Card gx false := ⟨Group323.side25951,Group323.side25951_sound⟩
def t25952 : Card gx false := ⟨Group323.side25952,Group323.side25952_sound⟩
def t25953 : Card gx false := ⟨Group324.side25953,Group324.side25953_sound⟩
def t25954 : Card gx false := ⟨Group324.side25954,Group324.side25954_sound⟩
def t25955 : Card gx false := ⟨Group324.side25955,Group324.side25955_sound⟩
def t25956 : Card gx false := ⟨Group324.side25956,Group324.side25956_sound⟩
def t25957 : Card gx false := ⟨Group324.side25957,Group324.side25957_sound⟩
def t25958 : Card gx false := ⟨Group324.side25958,Group324.side25958_sound⟩
def t25959 : Card gx false := ⟨Group324.side25959,Group324.side25959_sound⟩
def t25960 : Card gx false := ⟨Group324.side25960,Group324.side25960_sound⟩
def t25961 : Card gx false := ⟨Group324.side25961,Group324.side25961_sound⟩
def t25962 : Card gx false := ⟨Group324.side25962,Group324.side25962_sound⟩
def t25963 : Card gx false := ⟨Group324.side25963,Group324.side25963_sound⟩
def t25964 : Card gx false := ⟨Group324.side25964,Group324.side25964_sound⟩
def t25965 : Card gx false := ⟨Group324.side25965,Group324.side25965_sound⟩
def t25966 : Card gx false := ⟨Group324.side25966,Group324.side25966_sound⟩
def t25967 : Card gx false := ⟨Group324.side25967,Group324.side25967_sound⟩
def t25968 : Card gx false := ⟨Group324.side25968,Group324.side25968_sound⟩
def t25969 : Card gx false := ⟨Group324.side25969,Group324.side25969_sound⟩
def t25970 : Card gx false := ⟨Group324.side25970,Group324.side25970_sound⟩
def t25971 : Card gx false := ⟨Group324.side25971,Group324.side25971_sound⟩
def t25972 : Card gx false := ⟨Group324.side25972,Group324.side25972_sound⟩
def t25973 : Card gx false := ⟨Group324.side25973,Group324.side25973_sound⟩
def t25974 : Card gx false := ⟨Group324.side25974,Group324.side25974_sound⟩
def t25975 : Card gx false := ⟨Group324.side25975,Group324.side25975_sound⟩
def t25976 : Card gx false := ⟨Group324.side25976,Group324.side25976_sound⟩
def t25977 : Card gx false := ⟨Group324.side25977,Group324.side25977_sound⟩
def t21349 : Card gx false := ⟨Group278.side21349,Group278.side21349_sound⟩
def t25978 : Card gx false := ⟨Group324.side25978,Group324.side25978_sound⟩
def t25576 : Card gy true := ⟨Group319.side25576,Group319.side25576_sound⟩
def t21368 : Card gx false := ⟨Group278.side21368,Group278.side21368_sound⟩
def t25577 : Card gy true := ⟨Group319.side25577,Group319.side25577_sound⟩
def t25203 : Card gy true := ⟨Group315.side25203,Group315.side25203_sound⟩
def t25204 : Card gy true := ⟨Group315.side25204,Group315.side25204_sound⟩
def t21726 : Card gx false := ⟨Group282.side21726,Group282.side21726_sound⟩
def t21727 : Card gx false := ⟨Group282.side21727,Group282.side21727_sound⟩
def t25979 : Card gx false := ⟨Group324.side25979,Group324.side25979_sound⟩
def t25980 : Card gx false := ⟨Group324.side25980,Group324.side25980_sound⟩
def t25981 : Card gx false := ⟨Group324.side25981,Group324.side25981_sound⟩
def t25982 : Card gx false := ⟨Group324.side25982,Group324.side25982_sound⟩
def t25983 : Card gx false := ⟨Group324.side25983,Group324.side25983_sound⟩
def t25984 : Card gx false := ⟨Group324.side25984,Group324.side25984_sound⟩
def t25985 : Card gx false := ⟨Group324.side25985,Group324.side25985_sound⟩
def t25986 : Card gx false := ⟨Group324.side25986,Group324.side25986_sound⟩
def t25987 : Card gx false := ⟨Group324.side25987,Group324.side25987_sound⟩
def t21472 : Card gx false := ⟨Group280.side21472,Group280.side21472_sound⟩
def t25988 : Card gy true := ⟨Group324.side25988,Group324.side25988_sound⟩
def t25989 : Card gy true := ⟨Group324.side25989,Group324.side25989_sound⟩
def t25990 : Card gx false := ⟨Group324.side25990,Group324.side25990_sound⟩
def t25991 : Card gx false := ⟨Group324.side25991,Group324.side25991_sound⟩
def t25992 : Card gx false := ⟨Group324.side25992,Group324.side25992_sound⟩
def t25993 : Card gx false := ⟨Group324.side25993,Group324.side25993_sound⟩
def t25994 : Card gx false := ⟨Group324.side25994,Group324.side25994_sound⟩
def t21454 : Card gx false := ⟨Group279.side21454,Group279.side21454_sound⟩
def t21463 : Card gx false := ⟨Group279.side21463,Group279.side21463_sound⟩
def t21473 : Card gx false := ⟨Group280.side21473,Group280.side21473_sound⟩
def t25583 : Card gy true := ⟨Group319.side25583,Group319.side25583_sound⟩
def t25585 : Card gy true := ⟨Group319.side25585,Group319.side25585_sound⟩
def t25995 : Card gx false := ⟨Group324.side25995,Group324.side25995_sound⟩
def t25996 : Card gx false := ⟨Group324.side25996,Group324.side25996_sound⟩
def t25997 : Card gx false := ⟨Group324.side25997,Group324.side25997_sound⟩
def t25998 : Card gx false := ⟨Group324.side25998,Group324.side25998_sound⟩
def t25599 : Card gy true := ⟨Group319.side25599,Group319.side25599_sound⟩
def t25600 : Card gy true := ⟨Group319.side25600,Group319.side25600_sound⟩
def t25601 : Card gy true := ⟨Group319.side25601,Group319.side25601_sound⟩
def t25602 : Card gy true := ⟨Group319.side25602,Group319.side25602_sound⟩
def t25617 : Card gy true := ⟨Group319.side25617,Group319.side25617_sound⟩
def t25618 : Card gy true := ⟨Group319.side25618,Group319.side25618_sound⟩
def t25621 : Card gy true := ⟨Group319.side25621,Group319.side25621_sound⟩
def t25622 : Card gy true := ⟨Group319.side25622,Group319.side25622_sound⟩
def t25999 : Card gx false := ⟨Group324.side25999,Group324.side25999_sound⟩
def t26000 : Card gx false := ⟨Group324.side26000,Group324.side26000_sound⟩
def t21774 : Card gx false := ⟨Group283.side21774,Group283.side21774_sound⟩
def t21775 : Card gx false := ⟨Group283.side21775,Group283.side21775_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 377500000000000000000000000
(.left false 250000000000000000000000000
(.right false 188750000000000000000000000
(.stop 63 t21160 t25129)
(.left false 125000000000000000000000000
(.stop 63 t21162 t25131)
(.right false 283125000000000000000000000
(.stop 63 t21164 t25133)
(.stop 63 t21164 t25134))))
(.right false 188750000000000000000000000
(.left false 375000000000000000000000000
(.stop 63 t21165 t25129)
(.stop 63 t21166 t25129))
(.left false 375000000000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t21165 t25133)
(.stop 95 t21165 t25134))
(.right false 283125000000000000000000000
(.stop 95 t21166 t25133)
(.right true 176250000000000000000000000
(.stop 63 t21166 t25138)
(.stop 95 t21166 t25137))))))
(.left false 250000000000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t21162 t25141)
(.stop 95 t21162 t25140))
(.right true 176250000000000000000000000
(.stop 63 t21164 t25141)
(.right false 471875000000000000000000000
(.stop 63 t21164 t25145)
(.stop 95 t21164 t25146))))
(.left false 125000000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t21162 t25144)
(.stop 95 t21162 t25143))
(.right true 176250000000000000000000000
(.stop 63 t21164 t25144)
(.left false 187500000000000000000000000
(.stop 95 t21222 t25143)
(.stop 95 t21223 t25143)))))
(.right false 566250000000000000000000000
(.left false 375000000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t21165 t25141)
(.right false 471875000000000000000000000
(.stop 95 t21165 t25145)
(.left true 176250000000000000000000000
(.stop 95 t21179 t25146)
(.stop 95 t21178 t25146))))
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t21166 t25150)
(.stop 95 t21166 t25149))
(.left true 176250000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t21170 t25145)
(.stop 95 t21170 t25146))
(.right false 471875000000000000000000000
(.stop 95 t21169 t25145)
(.stop 95 t21169 t25146)))))
(.left false 375000000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t21165 t25144)
(.left true 176250000000000000000000000
(.stop 127 t21179 t25143)
(.left false 312500000000000000000000000
(.stop 95 t21224 t25143)
(.stop 95 t21226 t25143))))
(.right true 176250000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t21170 t25144)
(.stop 95 t21169 t25144))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t21230 t25143)
(.stop 95 t21229 t25143))
(.right false 660625000000000000000000000
(.stop 95 t21169 t25153)
(.stop 95 t21169 t25154))))))))
(.right false 377500000000000000000000000
(.left false 750000000000000000000000000
(.right false 188750000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t21182 t25129)
(.stop 95 t21183 t25129))
(.right false 283125000000000000000000000
(.left false 625000000000000000000000000
(.left true 176250000000000000000000000
(.stop 63 t21187 t25133)
(.stop 63 t21186 t25133))
(.left true 176250000000000000000000000
(.stop 63 t21185 t25133)
(.stop 95 t21184 t25133)))
(.left true 176250000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t21187 t25134)
(.stop 95 t21185 t25134))
(.left false 625000000000000000000000000
(.stop 95 t21186 t25134)
(.right true 176250000000000000000000000
(.stop 63 t21184 t25138)
(.stop 95 t21184 t25137))))))
(.right false 188750000000000000000000000
(.left false 875000000000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t21188 t25156)
(.stop 95 t21188 t25157))
(.right false 94375000000000000000000000
(.stop 63 t21189 t25156)
(.stop 95 t21189 t25157)))
(.right false 283125000000000000000000000
(.left true 176250000000000000000000000
(.stop 127 t21192 t25133)
(.left false 875000000000000000000000000
(.stop 95 t21190 t25133)
(.stop 95 t21191 t25133)))
(.left true 176250000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t21196 t25134)
(.stop 95 t21197 t25134))
(.right true 176250000000000000000000000
(.stop 95 t21193 t25138)
(.left false 875000000000000000000000000
(.stop 95 t21190 t25137)
(.stop 95 t21191 t25137)))))))
(.left false 750000000000000000000000000
(.right false 566250000000000000000000000
(.right true 176250000000000000000000000
(.left true 176250000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t21187 t25141)
(.stop 95 t21185 t25141))
(.left false 625000000000000000000000000
(.stop 95 t21186 t25141)
(.stop 127 t21184 t25141)))
(.left true 176250000000000000000000000
(.right false 471875000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t21187 t25145)
(.stop 95 t21185 t25145))
(.left false 625000000000000000000000000
(.stop 95 t21187 t25146)
(.stop 95 t21185 t25146)))
(.left false 625000000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t21186 t25145)
(.stop 95 t21186 t25146))
(.right false 471875000000000000000000000
(.stop 95 t21184 t25145)
(.stop 95 t21184 t25146)))))
(.right true 176250000000000000000000000
(.left true 176250000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t21187 t25144)
(.stop 95 t21185 t25144))
(.left false 625000000000000000000000000
(.stop 95 t21186 t25144)
(.stop 95 t21184 t25144)))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 127 t21204 t25143)
(.left false 625000000000000000000000000
(.stop 95 t21202 t25143)
(.stop 95 t21203 t25143)))
(.left false 625000000000000000000000000
(.right true 220312500000000000000000000
(.stop 95 t21186 t25170)
(.right false 660625000000000000000000000
(.stop 95 t21186 t25329)
(.stop 95 t21186 t25330)))
(.right true 220312500000000000000000000
(.stop 95 t21184 t25170)
(.left true 220312500000000000000000000
(.stop 127 t21201 t25169)
(.stop 127 t21200 t25169)))))))
(.right false 566250000000000000000000000
(.right true 176250000000000000000000000
(.left true 176250000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t21196 t25141)
(.stop 95 t21197 t25141))
(.right true 102812500000000000000000000
(.stop 95 t21193 t25150)
(.left false 875000000000000000000000000
(.stop 95 t21190 t25149)
(.stop 95 t21191 t25149))))
(.left true 176250000000000000000000000
(.right false 471875000000000000000000000
(.left true 102812500000000000000000000
(.stop 63 t21206 t25145)
(.stop 95 t21205 t25145))
(.left true 102812500000000000000000000
(.stop 95 t21206 t25146)
(.stop 95 t21205 t25146)))
(.right false 471875000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t21190 t25145)
(.stop 95 t21191 t25145))
(.left false 875000000000000000000000000
(.stop 95 t21190 t25146)
(.right true 220312500000000000000000000
(.stop 95 t21191 t25324)
(.stop 95 t21191 t25323))))))
(.right true 176250000000000000000000000
(.left true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t21192 t25176)
(.stop 95 t21192 t25175))
(.right true 102812500000000000000000000
(.stop 95 t21193 t25176)
(.stop 95 t21193 t25175)))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 127 t21206 t25143)
(.left false 875000000000000000000000000
(.stop 95 t21237 t25143)
(.stop 95 t21238 t25143)))
(.right true 220312500000000000000000000
(.left false 875000000000000000000000000
(.stop 127 t21190 t25170)
(.stop 127 t21191 t25170))
(.left false 875000000000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t21210 t25169)
(.stop 127 t21209 t25169))
(.left true 220312500000000000000000000
(.stop 127 t21212 t25169)
(.stop 127 t21211 t25169))))))))))

theorem tree11_ok : Route.test 92 359 61104327457315 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 377500000000000000000000000
(.left false 250000000000000000000000000
(.right false 188750000000000000000000000
(.stop 63 t21160 t25184)
(.right false 283125000000000000000000000
(.stop 95 t21160 t25185)
(.left false 125000000000000000000000000
(.stop 63 t21162 t25186)
(.stop 95 t21164 t25186))))
(.right false 188750000000000000000000000
(.left false 375000000000000000000000000
(.stop 63 t21165 t25184)
(.right false 94375000000000000000000000
(.stop 63 t21166 t25187)
(.stop 63 t21166 t25188)))
(.left false 375000000000000000000000000
(.right false 283125000000000000000000000
(.stop 95 t21165 t25185)
(.left true 176250000000000000000000000
(.stop 95 t21179 t25186)
(.stop 95 t21178 t25186)))
(.right false 283125000000000000000000000
(.left true 176250000000000000000000000
(.stop 63 t21170 t25185)
(.stop 95 t21169 t25185))
(.left true 176250000000000000000000000
(.stop 95 t21170 t25186)
(.stop 127 t21169 t25186))))))
(.right false 566250000000000000000000000
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t21162 t25193)
(.stop 95 t21162 t25194))
(.right false 471875000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t21222 t25193)
(.stop 95 t21223 t25193))
(.left false 187500000000000000000000000
(.stop 95 t21222 t25194)
(.left true 176250000000000000000000000
(.stop 95 t25626 t25194)
(.stop 95 t25625 t25194)))))
(.left false 375000000000000000000000000
(.right false 471875000000000000000000000
(.left true 176250000000000000000000000
(.stop 127 t21179 t25193)
(.left false 312500000000000000000000000
(.stop 95 t21224 t25193)
(.stop 95 t21226 t25193)))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t21228 t25194)
(.stop 127 t21227 t25194))
(.left false 312500000000000000000000000
(.stop 95 t21224 t25194)
(.stop 127 t21226 t25194))))
(.right false 471875000000000000000000000
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t21230 t25193)
(.stop 95 t21229 t25193))
(.left false 437500000000000000000000000
(.stop 95 t25627 t25193)
(.stop 127 t25628 t25193)))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t21230 t25194)
(.stop 95 t21229 t25194))
(.left false 437500000000000000000000000
(.stop 127 t25627 t25194)
(.stop 127 t25628 t25194))))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 660625000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t25629 t25201)
(.stop 95 t25630 t25201))
(.left false 62500000000000000000000000
(.stop 95 t25629 t25202)
(.stop 95 t25630 t25202)))
(.right false 660625000000000000000000000
(.left false 187500000000000000000000000
(.stop 127 t21222 t25201)
(.left true 176250000000000000000000000
(.stop 95 t25626 t25201)
(.stop 95 t25625 t25201)))
(.left false 187500000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t25632 t25202)
(.stop 95 t25631 t25202))
(.left true 176250000000000000000000000
(.stop 127 t25626 t25202)
(.stop 127 t25625 t25202)))))
(.left false 375000000000000000000000000
(.left true 176250000000000000000000000
(.right false 660625000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t21228 t25201)
(.stop 159 t21227 t25201))
(.left true 102812500000000000000000000
(.stop 127 t21228 t25202)
(.left false 312500000000000000000000000
(.stop 95 t25633 t25202)
(.stop 95 t25634 t25202))))
(.left false 312500000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t21224 t25201)
(.stop 127 t21224 t25202))
(.right false 660625000000000000000000000
(.stop 127 t21226 t25201)
(.stop 127 t21226 t25202))))
(.left true 176250000000000000000000000
(.right false 660625000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t21230 t25201)
(.stop 127 t21229 t25201))
(.left true 102812500000000000000000000
(.stop 127 t21230 t25202)
(.stop 127 t21229 t25202)))
(.right false 660625000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t25627 t25201)
(.stop 159 t25628 t25201))
(.left false 437500000000000000000000000
(.stop 127 t25627 t25202)
(.stop 159 t25628 t25202))))))))
(.right false 377500000000000000000000000
(.left false 750000000000000000000000000
(.right false 188750000000000000000000000
(.left false 625000000000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t21182 t25187)
(.stop 95 t21182 t25188))
(.right false 94375000000000000000000000
(.stop 63 t21183 t25187)
(.left true 176250000000000000000000000
(.stop 63 t21185 t25188)
(.stop 95 t21184 t25188))))
(.right false 283125000000000000000000000
(.left false 625000000000000000000000000
(.left true 176250000000000000000000000
(.stop 95 t21187 t25185)
(.stop 95 t21186 t25185))
(.left true 176250000000000000000000000
(.stop 95 t21185 t25185)
(.stop 95 t21184 t25185)))
(.left true 176250000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t21187 t25186)
(.stop 127 t21185 t25186))
(.left false 625000000000000000000000000
(.right false 330312500000000000000000000
(.stop 95 t21186 t25191)
(.stop 95 t21186 t25192))
(.right false 330312500000000000000000000
(.stop 95 t21184 t25191)
(.stop 127 t21184 t25192))))))
(.right false 188750000000000000000000000
(.right false 94375000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t21188 t25187)
(.stop 95 t21189 t25187))
(.left false 875000000000000000000000000
(.left true 176250000000000000000000000
(.stop 63 t21196 t25188)
(.stop 95 t21190 t25188))
(.left true 176250000000000000000000000
(.stop 63 t21197 t25188)
(.stop 95 t21191 t25188))))
(.right false 283125000000000000000000000
(.left true 176250000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t21196 t25185)
(.stop 95 t21197 t25185))
(.left false 875000000000000000000000000
(.stop 127 t21190 t25185)
(.right false 235937500000000000000000000
(.stop 95 t21191 t25189)
(.stop 95 t21191 t25190))))
(.left true 176250000000000000000000000
(.left false 875000000000000000000000000
(.stop 127 t21196 t25186)
(.left true 102812500000000000000000000
(.stop 63 t21240 t25186)
(.stop 95 t21238 t25186)))
(.left false 875000000000000000000000000
(.right false 330312500000000000000000000
(.stop 95 t21190 t25191)
(.stop 127 t21190 t25192))
(.right false 330312500000000000000000000
(.stop 95 t21191 t25191)
(.stop 127 t21191 t25192)))))))
(.left false 750000000000000000000000000
(.right false 566250000000000000000000000
(.left true 176250000000000000000000000
(.right false 471875000000000000000000000
(.left false 625000000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t21235 t25193)
(.stop 95 t21202 t25193))
(.left true 102812500000000000000000000
(.stop 95 t21236 t25193)
(.stop 95 t21203 t25193)))
(.left false 625000000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t21235 t25194)
(.stop 127 t21202 t25194))
(.left true 102812500000000000000000000
(.stop 95 t21236 t25194)
(.stop 127 t21203 t25194))))
(.right false 471875000000000000000000000
(.left false 625000000000000000000000000
(.right false 424687500000000000000000000
(.stop 127 t21186 t25209)
(.stop 127 t21186 t25210))
(.left true 220312500000000000000000000
(.stop 127 t21201 t25193)
(.stop 159 t21200 t25193)))
(.left false 625000000000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t21234 t25194)
(.stop 159 t21233 t25194))
(.left true 220312500000000000000000000
(.stop 127 t21201 t25194)
(.stop 159 t21200 t25194)))))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.right false 660625000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t21235 t25201)
(.stop 95 t21236 t25201))
(.left false 625000000000000000000000000
(.stop 127 t21235 t25202)
(.stop 127 t21236 t25202)))
(.left false 625000000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t21202 t25201)
(.stop 127 t21202 t25202))
(.right false 660625000000000000000000000
(.stop 127 t21203 t25201)
(.stop 127 t21203 t25202))))
(.left false 625000000000000000000000000
(.right false 660625000000000000000000000
(.left true 220312500000000000000000000
(.stop 159 t21234 t25201)
(.stop 159 t21233 t25201))
(.left true 220312500000000000000000000
(.stop 159 t21234 t25202)
(.stop 159 t21233 t25202)))
(.right false 660625000000000000000000000
(.left true 220312500000000000000000000
(.stop 159 t21201 t25201)
(.stop 159 t21200 t25201))
(.left true 220312500000000000000000000
(.stop 159 t21201 t25202)
(.stop 127 t21200 t25202))))))
(.right false 566250000000000000000000000
(.left true 176250000000000000000000000
(.right false 471875000000000000000000000
(.left true 102812500000000000000000000
(.stop 95 t21206 t25193)
(.left false 875000000000000000000000000
(.stop 95 t21237 t25193)
(.stop 95 t21238 t25193)))
(.left true 102812500000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t21239 t25194)
(.stop 95 t21240 t25194))
(.left false 875000000000000000000000000
(.stop 127 t21237 t25194)
(.stop 127 t21238 t25194))))
(.right false 471875000000000000000000000
(.left false 875000000000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t21210 t25193)
(.stop 159 t21209 t25193))
(.left true 220312500000000000000000000
(.stop 127 t21212 t25193)
(.stop 159 t21211 t25193)))
(.left false 875000000000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t21210 t25194)
(.stop 159 t21209 t25194))
(.left true 220312500000000000000000000
(.stop 127 t21212 t25194)
(.stop 159 t21211 t25194)))))
(.left true 176250000000000000000000000
(.left true 102812500000000000000000000
(.right false 660625000000000000000000000
(.left false 875000000000000000000000000
(.stop 127 t21239 t25201)
(.stop 127 t21240 t25201))
(.left false 875000000000000000000000000
(.stop 159 t21239 t25202)
(.left true 55078125000000000000000000
(.stop 95 t25636 t25202)
(.stop 95 t25635 t25202))))
(.left false 875000000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t21237 t25201)
(.stop 127 t21237 t25202))
(.right false 660625000000000000000000000
(.stop 127 t21238 t25201)
(.stop 127 t21238 t25202))))
(.right false 660625000000000000000000000
(.left false 875000000000000000000000000
(.left true 220312500000000000000000000
(.stop 159 t21210 t25201)
(.stop 159 t21209 t25201))
(.left true 220312500000000000000000000
(.stop 159 t21212 t25201)
(.stop 159 t21211 t25201)))
(.left false 875000000000000000000000000
(.left true 220312500000000000000000000
(.stop 127 t21210 t25202)
(.stop 127 t21209 t25202))
(.left true 220312500000000000000000000
(.stop 127 t21212 t25202)
(.stop 127 t21211 t25202)))))))))

theorem tree10_ok : Route.test 92 359 61104327457315 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1426250000000000000000000000
(.left false 250000000000000000000000000
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t21241 t25129)
(.stop 95 t21242 t25129))
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t21243 t25131)
(.right false 283125000000000000000000000
(.stop 47 t21244 t25133)
(.stop 63 t21244 t25134)))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t21245 t25133)
(.stop 63 t21245 t25134))
(.left true 402519531250000000000000000
(.right false 283125000000000000000000000
(.stop 63 t21246 t25133)
(.stop 63 t21246 t25134))
(.right false 283125000000000000000000000
(.stop 47 t21247 t25133)
(.stop 63 t21247 t25134))))))
(.left true 905078125000000000000000000
(.left false 125000000000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t21248 t25129)
(.stop 63 t21248 t25131))
(.right false 188750000000000000000000000
(.stop 47 t21249 t25129)
(.left true 700332031250000000000000000
(.stop 63 t21250 t25131)
(.stop 47 t21251 t25131))))
(.left false 125000000000000000000000000
(.stop 47 t21252 t25228)
(.stop 47 t21254 t25228))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t21243 t25141)
(.right false 471875000000000000000000000
(.stop 63 t21243 t25145)
(.stop 63 t21243 t25146)))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.stop 63 t21257 t25232)
(.stop 95 t21257 t25233))
(.right false 471875000000000000000000000
(.stop 63 t21258 t25232)
(.stop 63 t21258 t25233))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t21245 t25141)
(.right false 471875000000000000000000000
(.stop 95 t21245 t25145)
(.stop 95 t21245 t25146)))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.stop 95 t21246 t25141)
(.right false 471875000000000000000000000
(.stop 95 t21246 t25145)
(.left false 187500000000000000000000000
(.stop 63 t21259 t25146)
(.stop 95 t21260 t25146))))
(.right false 471875000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t21261 t25232)
(.stop 63 t21262 t25232))
(.left false 187500000000000000000000000
(.stop 63 t21261 t25233)
(.stop 95 t21262 t25233))))))
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t21243 t25144)
(.right false 660625000000000000000000000
(.stop 95 t21243 t25153)
(.stop 95 t21243 t25154)))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.stop 63 t21257 t25144)
(.right false 660625000000000000000000000
(.stop 95 t21257 t25153)
(.stop 95 t21257 t25154)))
(.right true 176250000000000000000000000
(.stop 63 t21258 t25144)
(.right false 660625000000000000000000000
(.stop 63 t21258 t25153)
(.stop 95 t21258 t25154)))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t21245 t25144)
(.left false 187500000000000000000000000
(.stop 127 t21263 t25143)
(.right false 660625000000000000000000000
(.stop 95 t21264 t25153)
(.stop 95 t21264 t25154))))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t21259 t25144)
(.stop 63 t21260 t25144))
(.left false 187500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t21259 t25153)
(.stop 95 t21259 t25154))
(.right false 660625000000000000000000000
(.stop 95 t21260 t25153)
(.stop 127 t21260 t25154))))
(.left false 187500000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t21261 t25144)
(.right false 660625000000000000000000000
(.stop 63 t21261 t25153)
(.stop 95 t21261 t25154)))
(.right true 176250000000000000000000000
(.stop 63 t21262 t25144)
(.right false 660625000000000000000000000
(.stop 95 t21262 t25153)
(.left true 463012695312500000000000000
(.stop 95 t25637 t25154)
(.stop 95 t25638 t25154)))))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.left true 700332031250000000000000000
(.stop 63 t21265 t25139)
(.stop 47 t21266 t25139))
(.left true 700332031250000000000000000
(.left false 187500000000000000000000000
(.stop 63 t21267 t25139)
(.right false 471875000000000000000000000
(.stop 47 t21268 t25232)
(.stop 63 t21268 t25233)))
(.stop 47 t21251 t25139)))
(.left false 125000000000000000000000000
(.left true 700332031250000000000000000
(.right false 660625000000000000000000000
(.stop 63 t21265 t25639)
(.left false 62500000000000000000000000
(.stop 63 t25640 t25641)
(.stop 63 t25642 t25641)))
(.stop 63 t21266 t25142))
(.left true 700332031250000000000000000
(.left false 187500000000000000000000000
(.right false 660625000000000000000000000
(.stop 63 t21267 t25639)
(.right true 176250000000000000000000000
(.stop 47 t21267 t25643)
(.stop 63 t21267 t25154)))
(.right false 660625000000000000000000000
(.right true 176250000000000000000000000
(.stop 47 t21268 t25644)
(.stop 63 t21268 t25153))
(.right true 176250000000000000000000000
(.stop 47 t21268 t25643)
(.left true 611918945312500000000000000
(.stop 63 t25645 t25154)
(.stop 63 t25646 t25154)))))
(.left false 187500000000000000000000000
(.stop 47 t21273 t25142)
(.stop 95 t21274 t25142)))))
(.left false 125000000000000000000000000
(.right false 566250000000000000000000000
(.stop 47 t21252 t25139)
(.stop 47 t21252 t25142))
(.right false 566250000000000000000000000
(.stop 47 t21254 t25139)
(.left true 1147050781250000000000000000
(.stop 47 t21275 t25142)
(.stop 31 t21276 t25142)))))))
(.left true 532812500000000000000000000
(.right false 377500000000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t21277 t25129)
(.left true 402519531250000000000000000
(.stop 63 t21279 t25129)
(.stop 63 t21280 t25129)))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t21277 t25133)
(.right true 176250000000000000000000000
(.stop 63 t21277 t25138)
(.stop 95 t21277 t25137)))
(.right false 283125000000000000000000000
(.left true 402519531250000000000000000
(.stop 63 t21279 t25133)
(.stop 63 t21280 t25133))
(.left true 402519531250000000000000000
(.left false 312500000000000000000000000
(.stop 63 t21281 t25134)
(.stop 95 t21282 t25134))
(.left false 312500000000000000000000000
(.stop 63 t21283 t25134)
(.stop 63 t21284 t25134))))))
(.right false 188750000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t21285 t25129)
(.left true 402519531250000000000000000
(.stop 95 t21286 t25129)
(.right false 94375000000000000000000000
(.stop 63 t21287 t25156)
(.stop 63 t21287 t25157))))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.stop 95 t21285 t25133)
(.right true 176250000000000000000000000
(.stop 95 t21285 t25138)
(.stop 95 t21285 t25137)))
(.right false 283125000000000000000000000
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.stop 63 t21296 t25133)
(.stop 95 t21297 t25133))
(.left false 437500000000000000000000000
(.stop 63 t21288 t25133)
(.stop 95 t21289 t25133)))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.stop 95 t21286 t25138)
(.stop 159 t21286 t25137))
(.left false 437500000000000000000000000
(.stop 127 t21288 t25134)
(.right true 176250000000000000000000000
(.stop 63 t21289 t25138)
(.stop 95 t21289 t25137))))))))
(.right false 566250000000000000000000000
(.left false 375000000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t21277 t25150)
(.stop 95 t21277 t25149))
(.right false 471875000000000000000000000
(.stop 95 t21277 t25145)
(.left false 312500000000000000000000000
(.stop 95 t21290 t25146)
(.stop 95 t21291 t25146))))
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t21281 t25141)
(.stop 95 t21282 t25141))
(.right false 471875000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t21281 t25145)
(.stop 95 t21282 t25145))
(.left false 312500000000000000000000000
(.stop 95 t21281 t25146)
(.stop 95 t21282 t25146))))
(.left false 312500000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t21283 t25232)
(.right true 176250000000000000000000000
(.stop 63 t21283 t25357)
(.stop 95 t21283 t25146)))
(.right true 176250000000000000000000000
(.stop 95 t21284 t25141)
(.right false 471875000000000000000000000
(.stop 95 t21284 t25145)
(.stop 127 t21284 t25146))))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t21285 t25150)
(.stop 95 t21285 t25149))
(.right false 471875000000000000000000000
(.stop 127 t21285 t25145)
(.left false 437500000000000000000000000
(.stop 95 t21306 t25146)
(.stop 95 t21307 t25146))))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.stop 63 t21286 t25150)
(.right false 471875000000000000000000000
(.stop 95 t21286 t25261)
(.stop 95 t21286 t25262)))
(.left false 437500000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t21288 t25356)
(.stop 95 t21288 t25357))
(.right false 471875000000000000000000000
(.stop 95 t21289 t25356)
(.stop 159 t21289 t25357))))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t21296 t25145)
(.stop 95 t21297 t25145))
(.left false 437500000000000000000000000
(.stop 127 t21296 t25146)
(.stop 159 t21297 t25146)))
(.right false 471875000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t21288 t25145)
(.left true 463012695312500000000000000
(.stop 95 t21300 t25145)
(.stop 95 t21301 t25145)))
(.left false 437500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t21298 t25146)
(.stop 95 t21299 t25146))
(.left true 463012695312500000000000000
(.stop 127 t21300 t25146)
(.left false 468750000000000000000000000
(.stop 95 t21316 t25146)
(.stop 127 t21317 t25146)))))))))
(.left false 375000000000000000000000000
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t21277 t25176)
(.stop 95 t21277 t25175))
(.left false 312500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t21290 t25153)
(.stop 95 t21290 t25154))
(.right false 660625000000000000000000000
(.stop 95 t21291 t25153)
(.stop 127 t21291 t25154))))
(.left false 312500000000000000000000000
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t21281 t25144)
(.stop 95 t21283 t25144))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 127 t21281 t25153)
(.left true 351333007812500000000000000
(.stop 95 t25647 t25154)
(.stop 95 t25648 t25154)))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t21292 t25153)
(.stop 95 t21293 t25153))
(.left true 463012695312500000000000000
(.left false 281250000000000000000000000
(.stop 95 t25649 t25154)
(.stop 95 t25650 t25154))
(.left false 281250000000000000000000000
(.stop 95 t25651 t25154)
(.stop 95 t25652 t25154))))))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.stop 63 t21282 t25176)
(.stop 95 t21282 t25175))
(.right true 102812500000000000000000000
(.stop 63 t21284 t25176)
(.stop 95 t21284 t25175)))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left true 351333007812500000000000000
(.stop 95 t21717 t25153)
(.stop 95 t21718 t25153))
(.left true 351333007812500000000000000
(.stop 95 t21717 t25154)
(.stop 127 t21718 t25154)))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21294 t25153)
(.stop 127 t21295 t25153))
(.left true 463012695312500000000000000
(.left false 343750000000000000000000000
(.stop 159 t25653 t25154)
(.right true 220312500000000000000000000
(.stop 95 t25654 t25331)
(.stop 127 t25654 t25330)))
(.left false 343750000000000000000000000
(.right false 707812500000000000000000000
(.stop 95 t25655 t25656)
(.stop 127 t25655 t25657))
(.right false 707812500000000000000000000
(.stop 127 t25658 t25656)
(.left true 496749267578125000000000000
(.stop 127 t25659 t25657)
(.stop 127 t25660 t25657))))))))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t21285 t25176)
(.stop 95 t21285 t25175))
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t21306 t25153)
(.stop 127 t21306 t25154))
(.right false 660625000000000000000000000
(.stop 127 t21307 t25153)
(.stop 127 t21307 t25154))))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.stop 95 t21286 t25176)
(.left false 437500000000000000000000000
(.stop 95 t21296 t25175)
(.stop 95 t21297 t25175)))
(.left false 437500000000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t21288 t25176)
(.right false 660625000000000000000000000
(.stop 95 t21288 t25334)
(.stop 95 t21288 t25335)))
(.right true 102812500000000000000000000
(.stop 63 t21289 t25176)
(.right false 660625000000000000000000000
(.stop 95 t21289 t25334)
(.stop 95 t21289 t25335)))))
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.left true 351333007812500000000000000
(.stop 95 t21308 t25153)
(.stop 127 t21309 t25153))
(.right true 220312500000000000000000000
(.stop 127 t21296 t25331)
(.left true 351333007812500000000000000
(.stop 95 t21308 t25330)
(.stop 127 t21309 t25330))))
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t21297 t25336)
(.stop 159 t21297 t25329))
(.right true 220312500000000000000000000
(.stop 127 t21297 t25331)
(.stop 255 t21297 t25330))))
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.stop 95 t21298 t25336)
(.stop 127 t21298 t25329))
(.left false 406250000000000000000000000
(.stop 127 t21312 t25153)
(.right false 613437500000000000000000000
(.stop 95 t21313 t25661)
(.stop 127 t21313 t25662))))
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t21298 t25331)
(.left false 406250000000000000000000000
(.stop 159 t25663 t25330)
(.stop 159 t25664 t25330)))
(.left false 406250000000000000000000000
(.right false 707812500000000000000000000
(.stop 255 t21312 t25656)
(.right true 220312500000000000000000000
(.stop 95 t21312 t25668)
(.left true 496749267578125000000000000
(.stop 127 t25665 t25666)
(.stop 127 t25667 t25666))))
(.right true 220312500000000000000000000
(.stop 127 t21313 t25331)
(.right false 707812500000000000000000000
(.stop 159 t21313 t25669)
(.left true 496749267578125000000000000
(.stop 127 t25670 t25666)
(.stop 159 t25671 t25666)))))))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t21300 t25336)
(.stop 159 t21300 t25329))
(.right true 220312500000000000000000000
(.stop 159 t21301 t25336)
(.left false 468750000000000000000000000
(.stop 191 t21316 t25329)
(.right false 613437500000000000000000000
(.stop 127 t21317 t25672)
(.stop 159 t21317 t25673)))))
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t21300 t25331)
(.left false 468750000000000000000000000
(.stop 159 t25674 t25330)
(.stop 159 t25675 t25330)))
(.right true 220312500000000000000000000
(.left false 468750000000000000000000000
(.stop 159 t21316 t25331)
(.left true 496749267578125000000000000
(.stop 127 t25678 t25331)
(.stop 127 t25679 t25331)))
(.left false 468750000000000000000000000
(.left true 496749267578125000000000000
(.stop 255 t25676 t25330)
(.right false 707812500000000000000000000
(.stop 127 t25677 t25669)
(.stop 255 t25677 t25666)))
(.left true 496749267578125000000000000
(.stop 191 t25678 t25330)
(.right false 707812500000000000000000000
(.stop 159 t25679 t25669)
(.stop 319 t25679 t25666))))))))))))))
(.right false 377500000000000000000000000
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t21320 t25129)
(.stop 47 t21321 t25129))
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.stop 63 t21322 t25131)
(.stop 191 t21323 t25131))
(.stop 47 t21321 t25131)))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.left false 437500000000000000000000000
(.stop 47 t21326 t25129)
(.stop 63 t21327 t25129))
(.stop 47 t21325 t25129))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t21326 t25133)
(.stop 63 t21327 t25133))
(.left false 437500000000000000000000000
(.stop 95 t21326 t25134)
(.left true 611918945312500000000000000
(.stop 95 t21344 t25134)
(.stop 63 t21345 t25134))))
(.left false 437500000000000000000000000
(.stop 63 t21328 t25131)
(.right false 283125000000000000000000000
(.stop 47 t21329 t25133)
(.stop 63 t21329 t25134))))))
(.left false 375000000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t21330 t25228)
(.stop 31 t21331 t25228))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.stop 47 t21332 t25129)
(.stop 47 t21332 t25131))
(.stop 31 t21333 t25228))))
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t21322 t25232)
(.left true 611918945312500000000000000
(.stop 63 t21336 t25233)
(.stop 63 t21337 t25233)))
(.right false 471875000000000000000000000
(.stop 95 t21323 t25232)
(.right true 176250000000000000000000000
(.stop 63 t21323 t25357)
(.stop 127 t21323 t25146))))
(.left false 312500000000000000000000000
(.stop 47 t21334 t25139)
(.stop 127 t21335 t25139)))
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t21322 t25144)
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 63 t21336 t25153)
(.stop 63 t21337 t25153))
(.left true 611918945312500000000000000
(.left false 281250000000000000000000000
(.stop 95 t25680 t25154)
(.stop 95 t25681 t25154))
(.stop 63 t21337 t25154))))
(.right true 176250000000000000000000000
(.right false 660625000000000000000000000
(.stop 63 t21323 t25644)
(.stop 63 t21323 t25643))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t21338 t25153)
(.stop 63 t21339 t25153))
(.left true 611918945312500000000000000
(.left false 343750000000000000000000000
(.left true 571202392578125000000000000
(.stop 95 t25682 t25154)
(.stop 95 t25683 t25154))
(.left true 571202392578125000000000000
(.right false 707812500000000000000000000
(.stop 95 t25684 t25656)
(.stop 95 t25684 t25657))
(.stop 127 t25685 t25154)))
(.left false 343750000000000000000000000
(.stop 95 t25686 t25154)
(.stop 95 t25687 t25154))))))
(.left false 312500000000000000000000000
(.right false 660625000000000000000000000
(.stop 63 t21334 t25639)
(.stop 95 t21334 t25641))
(.right false 660625000000000000000000000
(.stop 95 t21335 t25639)
(.left true 798051757812500000000000000
(.stop 95 t21340 t25641)
(.stop 47 t21341 t25641))))))
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.left false 437500000000000000000000000
(.right false 471875000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t21326 t25356)
(.stop 95 t21326 t25145))
(.right true 176250000000000000000000000
(.stop 63 t21326 t25357)
(.left true 611918945312500000000000000
(.stop 95 t21342 t25146)
(.stop 95 t21343 t25146))))
(.right true 176250000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t21327 t25356)
(.stop 95 t21327 t25357))
(.right false 471875000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t21344 t25145)
(.stop 95 t21345 t25145))
(.left true 611918945312500000000000000
(.left false 468750000000000000000000000
(.stop 95 t21350 t25146)
(.stop 95 t21351 t25146))
(.stop 95 t21345 t25146)))))
(.left false 437500000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t21328 t25232)
(.stop 95 t21328 t25233))
(.right false 471875000000000000000000000
(.stop 95 t21329 t25232)
(.left true 798051757812500000000000000
(.stop 95 t21346 t25233)
(.stop 47 t21347 t25233)))))
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t21326 t25644)
(.left true 611918945312500000000000000
(.stop 95 t21342 t25643)
(.stop 63 t21343 t25643)))
(.right true 102812500000000000000000000
(.stop 63 t21327 t25176)
(.left true 611918945312500000000000000
(.stop 95 t21344 t25175)
(.stop 95 t21345 t25175))))
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.left false 406250000000000000000000000
(.stop 95 t21348 t25153)
(.left true 571202392578125000000000000
(.stop 127 t25688 t25153)
(.stop 95 t25689 t25153)))
(.stop 127 t21343 t25153))
(.left true 611918945312500000000000000
(.left false 406250000000000000000000000
(.left true 571202392578125000000000000
(.right false 707812500000000000000000000
(.stop 95 t25690 t25656)
(.right true 220312500000000000000000000
(.stop 95 t25690 t25668)
(.stop 127 t25690 t25666)))
(.right false 707812500000000000000000000
(.stop 95 t25691 t25656)
(.stop 127 t25691 t25657)))
(.left true 571202392578125000000000000
(.right false 707812500000000000000000000
(.stop 127 t25688 t25656)
(.right true 220312500000000000000000000
(.stop 95 t25688 t25668)
(.stop 159 t25688 t25666)))
(.right false 707812500000000000000000000
(.stop 127 t25689 t25656)
(.right true 220312500000000000000000000
(.stop 95 t25689 t25668)
(.stop 159 t25689 t25666)))))
(.left false 406250000000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t25692 t25154)
(.stop 95 t25693 t25154))
(.left true 654962158203125000000000000
(.right false 707812500000000000000000000
(.stop 95 t25694 t25656)
(.stop 127 t25694 t25657))
(.stop 95 t25695 t25154)))))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.left false 468750000000000000000000000
(.left true 571202392578125000000000000
(.stop 159 t25696 t25153)
(.stop 127 t25697 t25153))
(.left true 571202392578125000000000000
(.right true 220312500000000000000000000
(.stop 95 t25698 t25336)
(.stop 159 t25698 t25329))
(.right false 613437500000000000000000000
(.stop 95 t25699 t25661)
(.stop 127 t25699 t25662))))
(.left false 468750000000000000000000000
(.stop 127 t21352 t25153)
(.left true 654962158203125000000000000
(.stop 127 t21353 t25153)
(.stop 95 t21354 t25153))))
(.left true 611918945312500000000000000
(.left false 468750000000000000000000000
(.left true 571202392578125000000000000
(.right true 220312500000000000000000000
(.stop 127 t25696 t25331)
(.right false 707812500000000000000000000
(.stop 127 t25696 t25669)
(.left false 453125000000000000000000000
(.stop 191 t25700 t25666)
(.stop 255 t25701 t25666))))
(.right false 707812500000000000000000000
(.stop 191 t25697 t25656)
(.right true 220312500000000000000000000
(.stop 95 t25697 t25668)
(.left false 453125000000000000000000000
(.stop 159 t25702 t25666)
(.stop 255 t25703 t25666)))))
(.right true 220312500000000000000000000
(.left true 571202392578125000000000000
(.stop 159 t25698 t25331)
(.stop 127 t25699 t25331))
(.left true 571202392578125000000000000
(.right false 707812500000000000000000000
(.stop 159 t25698 t25669)
(.left false 484375000000000000000000000
(.left true 551716613769531250000000000
(.stop 191 t25704 t25666)
(.stop 191 t25705 t25666))
(.left true 551716613769531250000000000
(.stop 191 t25706 t25666)
(.stop 255 t25707 t25666))))
(.right false 707812500000000000000000000
(.stop 159 t25699 t25669)
(.left false 484375000000000000000000000
(.left true 591269836425781250000000000
(.stop 191 t25708 t25666)
(.stop 159 t25709 t25666))
(.left true 591269836425781250000000000
(.stop 255 t25710 t25666)
(.stop 191 t25711 t25666)))))))
(.left false 468750000000000000000000000
(.left true 654962158203125000000000000
(.right false 707812500000000000000000000
(.stop 95 t25712 t25656)
(.right true 220312500000000000000000000
(.stop 95 t25712 t25668)
(.stop 159 t25712 t25666)))
(.stop 127 t25713 t25154))
(.left true 654962158203125000000000000
(.right false 707812500000000000000000000
(.stop 159 t21353 t25656)
(.right true 220312500000000000000000000
(.stop 95 t21353 t25668)
(.left false 484375000000000000000000000
(.stop 159 t25714 t25666)
(.stop 191 t25715 t25666))))
(.right false 707812500000000000000000000
(.stop 95 t21354 t25656)
(.stop 127 t21354 t25657))))))))
(.left false 437500000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t21328 t25144)
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 63 t21356 t25153)
(.stop 95 t21356 t25154))
(.stop 63 t21357 t25143)))
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t21346 t25144)
(.stop 47 t21347 t25144))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t21346 t25153)
(.left false 468750000000000000000000000
(.stop 95 t25716 t25154)
(.stop 95 t25717 t25154)))
(.stop 95 t21347 t25143)))))))
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t21330 t25139)
(.stop 31 t21331 t25139))
(.left true 1147050781250000000000000000
(.stop 47 t21330 t25142)
(.stop 31 t21331 t25142)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 63 t21332 t25139)
(.stop 31 t21333 t25139))
(.left true 1147050781250000000000000000
(.left false 437500000000000000000000000
(.stop 47 t21358 t25142)
(.stop 63 t21359 t25142))
(.stop 31 t21333 t25142))))))))
(.left true 2915312500000000000000000000
(.left false 250000000000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.stop 31 t21360 t25228)
(.left false 125000000000000000000000000
(.stop 31 t21361 t25285)
(.stop 31 t21363 t25285)))
(.stop 31 t21364 t25287))
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left false 375000000000000000000000000
(.stop 31 t21366 t25228)
(.stop 31 t21367 t25228))
(.left false 375000000000000000000000000
(.stop 31 t21366 t25285)
(.stop 31 t21367 t25285)))
(.left false 375000000000000000000000000
(.stop 23 t25718 t25287)
(.stop 23 t25719 t25287))))
(.left false 250000000000000000000000000
(.left true 3883203125000000000000000000
(.stop 23 t21369 t25287)
(.stop 15 t21370 t25287))
(.left true 3883203125000000000000000000
(.stop 23 t21371 t25287)
(.stop 23 t21372 t25287)))))
(.left true 1426250000000000000000000000
(.left false 750000000000000000000000000
(.left true 532812500000000000000000000
(.right false 377500000000000000000000000
(.right false 188750000000000000000000000
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t21373 t25129)
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.stop 63 t21374 t25156)
(.stop 63 t21377 t25156))
(.left true 402519531250000000000000000
(.stop 95 t21374 t25157)
(.left false 562500000000000000000000000
(.stop 63 t21378 t25157)
(.stop 95 t21379 t25157)))))
(.left true 309453125000000000000000000
(.stop 95 t21380 t25129)
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.stop 63 t21381 t25156)
(.left false 687500000000000000000000000
(.stop 63 t21382 t25156)
(.stop 95 t21383 t25156)))
(.left true 402519531250000000000000000
(.stop 95 t21381 t25157)
(.left false 687500000000000000000000000
(.stop 127 t21382 t25157)
(.right true 176250000000000000000000000
(.stop 95 t21383 t25306)
(.stop 95 t21383 t25305)))))))
(.left false 625000000000000000000000000
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t21373 t25133)
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.stop 95 t21374 t25308)
(.stop 95 t21374 t25307))
(.left false 562500000000000000000000000
(.right true 176250000000000000000000000
(.stop 63 t21378 t25308)
(.stop 95 t21378 t25307))
(.right true 176250000000000000000000000
(.stop 95 t21379 t25308)
(.stop 127 t21379 t25307)))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t21373 t25138)
(.stop 95 t21373 t25137))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t21374 t25138)
(.left false 562500000000000000000000000
(.stop 95 t21378 t25138)
(.stop 127 t21379 t25138)))
(.left true 402519531250000000000000000
(.left false 562500000000000000000000000
(.stop 95 t21394 t25137)
(.stop 95 t21395 t25137))
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t21396 t25137)
(.stop 95 t21397 t25137))
(.left true 463012695312500000000000000
(.stop 95 t21398 t25137)
(.stop 95 t21399 t25137)))))))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 127 t21380 t25133)
(.left true 402519531250000000000000000
(.right true 176250000000000000000000000
(.stop 95 t21381 t25308)
(.stop 127 t21381 t25307))
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t21382 t25308)
(.right true 102812500000000000000000000
(.stop 95 t21383 t25314)
(.stop 95 t21383 t25313)))
(.left false 687500000000000000000000000
(.right false 235937500000000000000000000
(.stop 95 t21382 t25311)
(.stop 95 t21382 t25312))
(.right false 235937500000000000000000000
(.stop 95 t21383 t25311)
(.stop 127 t21383 t25312))))))
(.left true 309453125000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t21380 t25138)
(.stop 95 t21380 t25137))
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.stop 127 t21381 t25138)
(.left false 687500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t21382 t25318)
(.stop 95 t21382 t25317))
(.right true 102812500000000000000000000
(.stop 95 t21383 t25318)
(.stop 95 t21383 t25317))))
(.left true 402519531250000000000000000
(.left false 687500000000000000000000000
(.stop 95 t21402 t25137)
(.stop 95 t21403 t25137))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t21390 t25137)
(.stop 127 t21391 t25137))
(.left true 463012695312500000000000000
(.stop 95 t21384 t25137)
(.stop 127 t21385 t25137)))))))))
(.right false 566250000000000000000000000
(.left false 625000000000000000000000000
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t21373 t25150)
(.stop 95 t21373 t25149))
(.left true 402519531250000000000000000
(.right true 102812500000000000000000000
(.stop 95 t21374 t25150)
(.right false 471875000000000000000000000
(.stop 95 t21374 t25261)
(.stop 95 t21374 t25262)))
(.right true 102812500000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t21378 t25150)
(.stop 95 t21379 t25150))
(.right false 471875000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t21378 t25261)
(.stop 95 t21379 t25261))
(.left false 562500000000000000000000000
(.stop 95 t21378 t25262)
(.stop 127 t21379 t25262))))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 127 t21373 t25145)
(.stop 127 t21373 t25146))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.left false 562500000000000000000000000
(.stop 127 t21394 t25145)
(.stop 127 t21395 t25145))
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t21396 t25145)
(.stop 127 t21397 t25145))
(.left true 463012695312500000000000000
(.stop 127 t21398 t25145)
(.stop 191 t21399 t25145))))
(.left true 402519531250000000000000000
(.left false 562500000000000000000000000
(.right true 220312500000000000000000000
(.stop 95 t21394 t25324)
(.stop 127 t21394 t25323))
(.stop 159 t21395 t25146))
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.stop 191 t21396 t25146)
(.right true 220312500000000000000000000
(.stop 127 t21397 t25324)
(.stop 191 t21397 t25323)))
(.left true 463012695312500000000000000
(.stop 159 t21398 t25146)
(.right true 220312500000000000000000000
(.stop 127 t21399 t25324)
(.right false 519062500000000000000000000
(.stop 127 t21399 t25720)
(.stop 159 t21399 t25721)))))))))
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t21380 t25150)
(.stop 95 t21380 t25149))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t21381 t25150)
(.left false 687500000000000000000000000
(.stop 95 t21382 t25150)
(.right false 471875000000000000000000000
(.stop 95 t21383 t25327)
(.stop 95 t21383 t25328))))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.stop 95 t21381 t25261)
(.stop 95 t21381 t25262))
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t21382 t25261)
(.stop 127 t21383 t25261))
(.left false 687500000000000000000000000
(.stop 127 t21382 t25262)
(.stop 127 t21383 t25262))))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 127 t21380 t25145)
(.stop 127 t21380 t25146))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.left false 687500000000000000000000000
(.stop 127 t21402 t25145)
(.stop 127 t21403 t25145))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21390 t25145)
(.right true 220312500000000000000000000
(.stop 127 t21391 t25514)
(.stop 127 t21391 t25513)))
(.left true 463012695312500000000000000
(.stop 127 t21384 t25145)
(.right true 220312500000000000000000000
(.stop 127 t21385 t25514)
(.stop 127 t21385 t25513)))))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.stop 127 t21381 t25324)
(.stop 191 t21381 t25323))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21390 t25146)
(.right true 220312500000000000000000000
(.stop 127 t21391 t25324)
(.stop 191 t21391 t25323)))
(.right true 220312500000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21384 t25324)
(.stop 127 t21385 t25324))
(.left true 463012695312500000000000000
(.stop 127 t21384 t25323)
(.stop 159 t21385 t25323)))))))))
(.left false 625000000000000000000000000
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t21373 t25176)
(.stop 95 t21373 t25175))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t21374 t25176)
(.left false 562500000000000000000000000
(.stop 95 t21378 t25176)
(.stop 95 t21379 t25176)))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 95 t21374 t25334)
(.stop 95 t21374 t25335))
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t21378 t25334)
(.stop 159 t21378 t25335))
(.right false 660625000000000000000000000
(.stop 127 t21379 t25334)
(.left true 463012695312500000000000000
(.stop 95 t21398 t25335)
(.stop 95 t21399 t25335)))))))
(.left true 309453125000000000000000000
(.right true 220312500000000000000000000
(.stop 255 t21373 t25170)
(.right false 660625000000000000000000000
(.stop 127 t21373 t25329)
(.stop 127 t21373 t25330)))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left false 562500000000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t21394 t25336)
(.stop 127 t21394 t25329))
(.right true 220312500000000000000000000
(.stop 127 t21395 t25336)
(.stop 127 t21395 t25329)))
(.left false 562500000000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t21394 t25331)
(.stop 159 t21394 t25330))
(.right true 220312500000000000000000000
(.stop 127 t21395 t25331)
(.stop 127 t21395 t25330))))
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t21396 t25336)
(.stop 159 t21396 t25329))
(.right true 220312500000000000000000000
(.stop 255 t21397 t25336)
(.left false 531250000000000000000000000
(.right false 613437500000000000000000000
(.stop 127 t21404 t25672)
(.stop 159 t21404 t25673))
(.right false 613437500000000000000000000
(.stop 127 t21405 t25672)
(.stop 191 t21405 t25673)))))
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t21396 t25331)
(.left false 531250000000000000000000000
(.stop 159 t25722 t25330)
(.stop 127 t25723 t25330)))
(.right true 220312500000000000000000000
(.left false 531250000000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t25724 t25331)
(.stop 127 t25725 t25331))
(.right true 201953125000000000000000000
(.stop 95 t21405 t25729)
(.stop 159 t21405 t25728)))
(.left false 531250000000000000000000000
(.left true 496749267578125000000000000
(.stop 191 t25724 t25330)
(.right false 707812500000000000000000000
(.stop 159 t25725 t25669)
(.stop 255 t25725 t25666)))
(.left true 496749267578125000000000000
(.stop 159 t25726 t25330)
(.right false 707812500000000000000000000
(.stop 159 t25727 t25669)
(.stop 191 t25727 t25666)))))))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t21398 t25336)
(.stop 127 t21398 t25329))
(.right true 220312500000000000000000000
(.left false 593750000000000000000000000
(.stop 127 t21406 t25336)
(.stop 127 t21407 t25336))
(.left false 593750000000000000000000000
(.right false 613437500000000000000000000
(.stop 127 t21406 t25672)
(.stop 159 t21406 t25673))
(.stop 255 t21407 t25329))))
(.left true 463012695312500000000000000
(.right true 220312500000000000000000000
(.stop 127 t21398 t25331)
(.stop 159 t21398 t25330))
(.right true 220312500000000000000000000
(.right true 201953125000000000000000000
(.stop 127 t21399 t25729)
(.left false 593750000000000000000000000
(.stop 159 t21406 t25728)
(.stop 159 t21407 t25728)))
(.left false 593750000000000000000000000
(.left true 496749267578125000000000000
(.stop 159 t25730 t25330)
(.stop 255 t25731 t25330))
(.left true 496749267578125000000000000
(.stop 127 t25732 t25330)
(.stop 191 t25733 t25330))))))))))
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t21380 t25176)
(.stop 95 t21380 t25175))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t21381 t25176)
(.left false 687500000000000000000000000
(.stop 95 t21382 t25176)
(.stop 127 t21383 t25176)))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 95 t21381 t25334)
(.stop 95 t21381 t25335))
(.left false 687500000000000000000000000
(.right false 660625000000000000000000000
(.stop 159 t21382 t25334)
(.left true 463012695312500000000000000
(.stop 95 t21390 t25335)
(.stop 95 t21391 t25335)))
(.right false 660625000000000000000000000
(.stop 127 t21383 t25334)
(.stop 159 t21383 t25335))))))
(.left true 309453125000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t21380 t25170)
(.right false 660625000000000000000000000
(.stop 127 t21380 t25329)
(.stop 127 t21380 t25330)))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.stop 159 t21381 t25336)
(.stop 159 t21381 t25331))
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t21402 t25329)
(.stop 127 t21403 t25329))
(.left false 687500000000000000000000000
(.stop 127 t21402 t25330)
(.stop 127 t21403 t25330))))
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.right true 220312500000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21390 t25336)
(.stop 191 t21391 t25336))
(.left true 463012695312500000000000000
(.stop 127 t21390 t25329)
(.right false 613437500000000000000000000
(.stop 159 t21391 t25672)
(.stop 191 t21391 t25673))))
(.right true 220312500000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21384 t25336)
(.stop 127 t21385 t25336))
(.left true 463012695312500000000000000
(.stop 127 t21384 t25329)
(.stop 159 t21385 t25329))))
(.right true 220312500000000000000000000
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21390 t25331)
(.right true 201953125000000000000000000
(.stop 127 t21391 t25729)
(.stop 159 t21391 t25728)))
(.left true 463012695312500000000000000
(.stop 127 t21384 t25331)
(.stop 159 t21385 t25331)))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21390 t25330)
(.left true 496749267578125000000000000
(.stop 159 t25734 t25330)
(.stop 255 t25735 t25330)))
(.left true 463012695312500000000000000
(.stop 127 t21384 t25330)
(.stop 191 t21385 t25330)))))))))))
(.right false 377500000000000000000000000
(.left true 905078125000000000000000000
(.left false 625000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.left false 562500000000000000000000000
(.stop 95 t21408 t25129)
(.right false 94375000000000000000000000
(.stop 63 t21409 t25156)
(.stop 95 t21409 t25157)))
(.left false 562500000000000000000000000
(.stop 63 t21410 t25129)
(.stop 63 t21411 t25129)))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t21408 t25133)
(.left true 611918945312500000000000000
(.stop 95 t21412 t25133)
(.stop 95 t21413 t25133)))
(.left false 562500000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t21408 t25138)
(.left true 611918945312500000000000000
(.stop 95 t21433 t25137)
(.stop 95 t21434 t25137)))
(.right true 176250000000000000000000000
(.stop 95 t21409 t25138)
(.left true 611918945312500000000000000
(.stop 95 t21412 t25137)
(.stop 95 t21413 t25137)))))
(.left false 562500000000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t21410 t25133)
(.stop 95 t21410 t25134))
(.right false 283125000000000000000000000
(.stop 95 t21411 t25133)
(.left true 798051757812500000000000000
(.stop 95 t21414 t25134)
(.stop 63 t21415 t25134))))))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t21416 t25156)
(.stop 95 t21417 t25156))
(.left false 687500000000000000000000000
(.stop 159 t21416 t25157)
(.left true 611918945312500000000000000
(.stop 127 t21418 t25157)
(.stop 95 t21419 t25157))))
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t21420 t25129)
(.stop 63 t21421 t25129))
(.left true 798051757812500000000000000
(.right false 94375000000000000000000000
(.stop 63 t21422 t25156)
(.stop 95 t21422 t25157))
(.stop 63 t21423 t25129))))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 687500000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t21416 t25308)
(.left true 611918945312500000000000000
(.stop 95 t21424 t25307)
(.stop 95 t21425 t25307)))
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t21418 t25308)
(.stop 95 t21419 t25308))
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.stop 95 t21418 t25311)
(.stop 95 t21418 t25312))
(.stop 127 t21419 t25307))))
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t21424 t25138)
(.stop 95 t21425 t25138))
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.stop 95 t21418 t25318)
(.stop 95 t21418 t25317))
(.right true 102812500000000000000000000
(.stop 95 t21419 t25318)
(.stop 95 t21419 t25317))))
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t21424 t25137)
(.stop 127 t21425 t25137))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 95 t21418 t25403)
(.stop 127 t21418 t25404))
(.right false 330312500000000000000000000
(.stop 95 t21419 t25403)
(.stop 127 t21419 t25404))))))
(.right false 283125000000000000000000000
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t21420 t25133)
(.stop 63 t21421 t25133))
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.stop 95 t21422 t25308)
(.stop 95 t21422 t25307))
(.stop 63 t21423 t25133)))
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.stop 95 t21420 t25138)
(.stop 95 t21420 t25137))
(.stop 63 t21421 t25134))
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.stop 95 t21422 t25138)
(.stop 127 t21422 t25137))
(.stop 159 t21423 t25134)))))))
(.left false 625000000000000000000000000
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.stop 47 t21426 t25129)
(.left false 562500000000000000000000000
(.stop 47 t21427 t25131)
(.stop 47 t21428 t25131)))
(.stop 47 t21429 t25228))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.left false 687500000000000000000000000
(.stop 47 t21430 t25129)
(.stop 63 t21431 t25129))
(.left false 687500000000000000000000000
(.stop 63 t21430 t25131)
(.right false 283125000000000000000000000
(.stop 63 t21431 t25133)
(.stop 63 t21431 t25134))))
(.stop 63 t21432 t25228))))
(.left true 905078125000000000000000000
(.left false 625000000000000000000000000
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.left false 562500000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t21408 t25356)
(.left true 611918945312500000000000000
(.stop 95 t21433 t25357)
(.stop 95 t21434 t25357)))
(.right false 471875000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t21412 t25356)
(.stop 95 t21413 t25356))
(.right true 102812500000000000000000000
(.stop 63 t21409 t25328)
(.stop 127 t21409 t25262))))
(.right false 471875000000000000000000000
(.left false 562500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t21433 t25145)
(.stop 95 t21434 t25145))
(.left true 611918945312500000000000000
(.right false 424687500000000000000000000
(.stop 95 t21412 t25736)
(.stop 127 t21412 t25737))
(.left false 593750000000000000000000000
(.stop 95 t21447 t25145)
(.stop 95 t21448 t25145))))
(.left false 562500000000000000000000000
(.left true 611918945312500000000000000
(.left false 531250000000000000000000000
(.stop 127 t21439 t25146)
(.right true 220312500000000000000000000
(.stop 95 t21440 t25324)
(.stop 127 t21440 t25323)))
(.left false 531250000000000000000000000
(.stop 95 t21437 t25146)
(.stop 127 t21438 t25146)))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 255 t21412 t25324)
(.left false 593750000000000000000000000
(.stop 159 t21445 t25323)
(.stop 191 t21446 t25323)))
(.left false 593750000000000000000000000
(.left true 654962158203125000000000000
(.stop 127 t21736 t25146)
(.stop 95 t21737 t25146))
(.left true 654962158203125000000000000
(.stop 159 t21738 t25146)
(.stop 127 t21739 t25146)))))))
(.left false 562500000000000000000000000
(.right false 471875000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t21435 t25232)
(.stop 63 t21436 t25232))
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.stop 63 t21435 t25357)
(.stop 95 t21435 t25146))
(.stop 63 t21436 t25233)))
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.stop 63 t21414 t25356)
(.stop 95 t21414 t25357))
(.stop 63 t21415 t25141))
(.right false 471875000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t21414 t25145)
(.stop 63 t21415 t25145))
(.left true 798051757812500000000000000
(.stop 159 t21414 t25146)
(.stop 63 t21415 t25146))))))
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.left false 562500000000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t21408 t25176)
(.left true 611918945312500000000000000
(.right false 660625000000000000000000000
(.stop 95 t21433 t25334)
(.stop 95 t21433 t25335))
(.right false 660625000000000000000000000
(.stop 95 t21434 t25334)
(.stop 95 t21434 t25335))))
(.right true 102812500000000000000000000
(.stop 95 t21409 t25176)
(.left true 611918945312500000000000000
(.right false 660625000000000000000000000
(.stop 95 t21412 t25334)
(.stop 127 t21412 t25335))
(.right false 660625000000000000000000000
(.stop 95 t21413 t25334)
(.stop 95 t21413 t25335)))))
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.left false 531250000000000000000000000
(.stop 127 t21439 t25336)
(.stop 159 t21440 t25336))
(.left false 531250000000000000000000000
(.left true 571202392578125000000000000
(.stop 191 t25738 t25329)
(.stop 159 t25739 t25329))
(.left true 571202392578125000000000000
(.stop 255 t21734 t25329)
(.stop 191 t21735 t25329))))
(.left false 531250000000000000000000000
(.left true 654962158203125000000000000
(.right false 613437500000000000000000000
(.stop 95 t21441 t25661)
(.stop 127 t21441 t25662))
(.stop 95 t21442 t25153))
(.left true 654962158203125000000000000
(.right true 220312500000000000000000000
(.stop 95 t21443 t25336)
(.stop 191 t21443 t25329))
(.stop 159 t21444 t25153))))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.left false 531250000000000000000000000
(.left true 571202392578125000000000000
(.stop 159 t25738 t25331)
(.stop 159 t25739 t25331))
(.left true 571202392578125000000000000
(.stop 255 t21734 t25331)
(.stop 319 t21735 t25331)))
(.left false 531250000000000000000000000
(.left true 571202392578125000000000000
(.right false 707812500000000000000000000
(.stop 191 t25738 t25669)
(.left false 515625000000000000000000000
(.left true 551716613769531250000000000
(.stop 191 t25740 t25666)
(.stop 255 t25741 t25666))
(.left true 551716613769531250000000000
(.stop 191 t25742 t25666)
(.stop 255 t25743 t25666))))
(.right false 707812500000000000000000000
(.stop 159 t25739 t25669)
(.left false 515625000000000000000000000
(.left true 591269836425781250000000000
(.stop 255 t25744 t25666)
(.stop 255 t25745 t25666))
(.left true 591269836425781250000000000
(.stop 319 t25746 t25666)
(.stop 255 t25747 t25666)))))
(.left true 571202392578125000000000000
(.right false 707812500000000000000000000
(.stop 191 t21734 t25669)
(.left true 551716613769531250000000000
(.stop 255 t25748 t25666)
(.left false 546875000000000000000000000
(.stop 255 t25749 t25666)
(.stop 255 t25750 t25666))))
(.right false 707812500000000000000000000
(.stop 191 t21735 t25669)
(.left true 591269836425781250000000000
(.left false 546875000000000000000000000
(.right false 731406250000000000000000000
(.stop 159 t25751 t25752)
(.stop 255 t25751 t25753))
(.stop 319 t25754 t25666))
(.left false 546875000000000000000000000
(.stop 319 t25755 t25666)
(.stop 255 t25756 t25666)))))))
(.left false 531250000000000000000000000
(.left true 654962158203125000000000000
(.right true 220312500000000000000000000
(.stop 127 t21441 t25331)
(.right false 707812500000000000000000000
(.stop 159 t21441 t25669)
(.left false 515625000000000000000000000
(.left true 633149719238281250000000000
(.stop 191 t25757 t25666)
(.stop 127 t25758 t25666))
(.left true 633149719238281250000000000
(.stop 191 t25759 t25666)
(.stop 159 t25760 t25666)))))
(.right false 707812500000000000000000000
(.stop 127 t21442 t25656)
(.right true 220312500000000000000000000
(.stop 95 t21442 t25668)
(.stop 159 t21442 t25666))))
(.right true 220312500000000000000000000
(.left true 654962158203125000000000000
(.stop 191 t21443 t25331)
(.stop 127 t21444 t25331))
(.left true 654962158203125000000000000
(.right false 707812500000000000000000000
(.stop 191 t21443 t25669)
(.left true 633149719238281250000000000
(.left false 546875000000000000000000000
(.stop 255 t25761 t25666)
(.stop 255 t25762 t25666))
(.stop 255 t25763 t25666)))
(.right false 707812500000000000000000000
(.stop 127 t21444 t25669)
(.stop 191 t21444 t25666)))))))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.left false 593750000000000000000000000
(.stop 191 t21445 t25336)
(.left true 571202392578125000000000000
(.stop 127 t21451 t25336)
(.stop 127 t21452 t25336)))
(.left false 593750000000000000000000000
(.left true 571202392578125000000000000
(.stop 255 t21449 t25329)
(.stop 255 t21450 t25329))
(.left true 571202392578125000000000000
(.stop 255 t21451 t25329)
(.stop 359 t21452 t25329))))
(.right true 220312500000000000000000000
(.left false 593750000000000000000000000
(.stop 159 t21447 t25336)
(.stop 191 t21448 t25336))
(.left false 593750000000000000000000000
(.left true 654962158203125000000000000
(.stop 191 t21736 t25329)
(.stop 159 t21737 t25329))
(.left true 654962158203125000000000000
(.stop 255 t21738 t25329)
(.stop 159 t21739 t25329)))))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.left false 593750000000000000000000000
(.left true 571202392578125000000000000
(.stop 255 t21449 t25331)
(.right false 707812500000000000000000000
(.stop 127 t21450 t25773)
(.stop 159 t21450 t25668)))
(.left true 571202392578125000000000000
(.stop 191 t21451 t25331)
(.right false 707812500000000000000000000
(.stop 127 t21452 t25773)
(.stop 159 t21452 t25668))))
(.left false 593750000000000000000000000
(.left true 571202392578125000000000000
(.right false 707812500000000000000000000
(.stop 191 t21449 t25669)
(.left true 551716613769531250000000000
(.stop 191 t25764 t25666)
(.stop 255 t25765 t25666)))
(.right false 707812500000000000000000000
(.stop 255 t21450 t25669)
(.left true 591269836425781250000000000
(.left false 578125000000000000000000000
(.stop 255 t25766 t25666)
(.stop 255 t25767 t25666))
(.left false 578125000000000000000000000
(.stop 255 t25768 t25666)
(.stop 255 t25769 t25666)))))
(.left true 571202392578125000000000000
(.right false 707812500000000000000000000
(.stop 191 t21451 t25669)
(.stop 255 t21451 t25666))
(.right false 707812500000000000000000000
(.stop 255 t21452 t25669)
(.left true 591269836425781250000000000
(.stop 255 t25770 t25666)
(.left false 609375000000000000000000000
(.stop 255 t25771 t25666)
(.stop 191 t25772 t25666)))))))
(.right true 220312500000000000000000000
(.left false 593750000000000000000000000
(.left true 654962158203125000000000000
(.stop 319 t21736 t25331)
(.stop 159 t21737 t25331))
(.left true 654962158203125000000000000
(.right false 707812500000000000000000000
(.stop 127 t21738 t25773)
(.stop 159 t21738 t25668))
(.stop 159 t21739 t25331)))
(.left false 593750000000000000000000000
(.left true 654962158203125000000000000
(.right false 707812500000000000000000000
(.stop 191 t21736 t25669)
(.left true 633149719238281250000000000
(.left false 578125000000000000000000000
(.stop 255 t25774 t25666)
(.stop 255 t25775 t25666))
(.left false 578125000000000000000000000
(.stop 191 t25776 t25666)
(.stop 191 t25777 t25666))))
(.right false 707812500000000000000000000
(.stop 159 t21737 t25669)
(.stop 255 t21737 t25666)))
(.left true 654962158203125000000000000
(.right false 707812500000000000000000000
(.stop 191 t21738 t25669)
(.left true 633149719238281250000000000
(.stop 319 t25778 t25666)
(.stop 255 t25779 t25666)))
(.right false 707812500000000000000000000
(.stop 159 t21739 t25669)
(.stop 319 t21739 t25666)))))))))
(.right true 176250000000000000000000000
(.left false 562500000000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 63 t21435 t25644)
(.stop 95 t21435 t25643))
(.stop 63 t21436 t25144))
(.left true 798051757812500000000000000
(.right true 102812500000000000000000000
(.stop 63 t21414 t25176)
(.right false 660625000000000000000000000
(.stop 95 t21414 t25334)
(.stop 95 t21414 t25335)))
(.stop 95 t21415 t25144)))
(.left false 562500000000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.left false 531250000000000000000000000
(.stop 95 t25780 t25153)
(.stop 95 t25781 t25153))
(.left false 531250000000000000000000000
(.left true 748028564453125000000000000
(.stop 127 t25782 t25154)
(.stop 95 t25783 t25154))
(.left true 748028564453125000000000000
(.stop 159 t25784 t25154)
(.stop 95 t25785 t25154))))
(.right false 660625000000000000000000000
(.stop 63 t21436 t25153)
(.stop 63 t21436 t25154)))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.left false 593750000000000000000000000
(.stop 159 t21453 t25153)
(.left true 748028564453125000000000000
(.stop 127 t25786 t25153)
(.stop 95 t25787 t25153)))
(.left false 593750000000000000000000000
(.left true 748028564453125000000000000
(.right true 220312500000000000000000000
(.stop 95 t25788 t25331)
(.stop 159 t25788 t25330))
(.stop 95 t25789 t25154))
(.left true 748028564453125000000000000
(.right true 220312500000000000000000000
(.stop 127 t25786 t25331)
(.stop 159 t25786 t25330))
(.stop 95 t25787 t25154))))
(.right false 660625000000000000000000000
(.stop 95 t21415 t25153)
(.stop 95 t21415 t25154)))))))
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t21416 t25150)
(.left true 611918945312500000000000000
(.stop 127 t21418 t25150)
(.stop 95 t21419 t25150)))
(.left false 687500000000000000000000000
(.right false 471875000000000000000000000
(.stop 127 t21416 t25261)
(.left true 611918945312500000000000000
(.stop 95 t21424 t25262)
(.stop 95 t21425 t25262)))
(.right false 471875000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t21418 t25261)
(.stop 95 t21419 t25261))
(.left true 611918945312500000000000000
(.stop 127 t21418 t25262)
(.stop 95 t21419 t25262)))))
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.right false 424687500000000000000000000
(.stop 127 t21424 t25736)
(.stop 159 t21424 t25737))
(.right false 424687500000000000000000000
(.stop 127 t21425 t25736)
(.stop 127 t21425 t25737)))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t21418 t25514)
(.right false 424687500000000000000000000
(.stop 127 t21418 t25790)
(.stop 127 t21418 t25791)))
(.right false 424687500000000000000000000
(.stop 127 t21419 t25736)
(.right true 220312500000000000000000000
(.stop 127 t21419 t25792)
(.stop 127 t21419 t25791)))))
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.left false 656250000000000000000000000
(.stop 127 t21467 t25324)
(.stop 159 t21468 t25324))
(.right false 519062500000000000000000000
(.stop 159 t21424 t25720)
(.left false 656250000000000000000000000
(.stop 159 t21467 t25721)
(.stop 159 t21468 t25721))))
(.right true 220312500000000000000000000
(.left false 656250000000000000000000000
(.stop 127 t21465 t25324)
(.stop 127 t21466 t25324))
(.left false 656250000000000000000000000
(.stop 191 t21465 t25323)
(.stop 191 t21466 t25323))))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.right false 519062500000000000000000000
(.stop 127 t21418 t25793)
(.stop 159 t21418 t25794))
(.right false 519062500000000000000000000
(.stop 159 t21418 t25720)
(.stop 255 t21418 t25721)))
(.right true 220312500000000000000000000
(.left false 718750000000000000000000000
(.stop 127 t25795 t25324)
(.stop 127 t25796 t25324))
(.left false 718750000000000000000000000
(.stop 159 t25795 t25323)
(.stop 191 t25796 t25323)))))))
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.stop 95 t21420 t25356)
(.right true 102812500000000000000000000
(.stop 63 t21420 t25328)
(.stop 95 t21420 t25262)))
(.stop 127 t21421 t25141))
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.right true 102812500000000000000000000
(.stop 63 t21422 t25327)
(.stop 95 t21422 t25261))
(.right true 102812500000000000000000000
(.stop 95 t21422 t25328)
(.stop 95 t21422 t25262)))
(.right false 471875000000000000000000000
(.stop 95 t21423 t25356)
(.stop 95 t21423 t25357))))
(.left false 687500000000000000000000000
(.right false 471875000000000000000000000
(.left true 798051757812500000000000000
(.stop 127 t21420 t25145)
(.stop 63 t21421 t25145))
(.left true 798051757812500000000000000
(.left false 656250000000000000000000000
(.stop 127 t21475 t25146)
(.stop 191 t21476 t25146))
(.stop 95 t21421 t25146)))
(.right false 471875000000000000000000000
(.left true 798051757812500000000000000
(.left false 718750000000000000000000000
(.stop 127 t21460 t25145)
(.stop 127 t21461 t25145))
(.stop 95 t21423 t25145))
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.stop 191 t21422 t25324)
(.left false 718750000000000000000000000
(.stop 127 t21460 t25323)
(.stop 159 t21461 t25323)))
(.stop 95 t21423 t25146))))))
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t21424 t25176)
(.stop 95 t21425 t25176))
(.left true 611918945312500000000000000
(.stop 95 t21418 t25176)
(.stop 95 t21419 t25176)))
(.left false 687500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t21424 t25334)
(.stop 95 t21425 t25334))
(.left true 611918945312500000000000000
(.stop 127 t21424 t25335)
(.stop 127 t21425 t25335)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t21418 t25334)
(.stop 127 t21419 t25334))
(.left true 611918945312500000000000000
(.stop 127 t21418 t25335)
(.stop 127 t21419 t25335)))))
(.left false 687500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.left false 656250000000000000000000000
(.left true 571202392578125000000000000
(.stop 127 t25797 t25336)
(.stop 159 t21742 t25336))
(.left true 571202392578125000000000000
(.stop 127 t25798 t25336)
(.stop 159 t21743 t25336)))
(.left true 571202392578125000000000000
(.left false 656250000000000000000000000
(.stop 191 t25797 t25329)
(.stop 159 t25798 t25329))
(.left false 656250000000000000000000000
(.stop 255 t21742 t25329)
(.stop 255 t21743 t25329))))
(.right true 220312500000000000000000000
(.left false 656250000000000000000000000
(.stop 255 t21465 t25336)
(.stop 191 t21466 t25336))
(.left false 656250000000000000000000000
(.left true 654962158203125000000000000
(.stop 255 t21744 t25329)
(.stop 191 t21746 t25329))
(.left true 654962158203125000000000000
(.stop 191 t21745 t25329)
(.stop 191 t21747 t25329)))))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.left false 656250000000000000000000000
(.left true 571202392578125000000000000
(.stop 159 t25797 t25331)
(.right true 201953125000000000000000000
(.stop 127 t21742 t25729)
(.stop 159 t21742 t25728)))
(.right true 201953125000000000000000000
(.stop 127 t21468 t25729)
(.stop 255 t21468 t25728)))
(.left true 571202392578125000000000000
(.left false 656250000000000000000000000
(.stop 255 t25797 t25330)
(.stop 191 t25798 t25330))
(.left false 656250000000000000000000000
(.right false 707812500000000000000000000
(.stop 191 t21742 t25669)
(.stop 319 t21742 t25666))
(.right false 707812500000000000000000000
(.stop 191 t21743 t25669)
(.stop 191 t21743 t25666)))))
(.right true 220312500000000000000000000
(.left false 656250000000000000000000000
(.left true 654962158203125000000000000
(.stop 255 t21744 t25331)
(.stop 191 t21746 t25331))
(.left true 654962158203125000000000000
(.stop 191 t21745 t25331)
(.stop 191 t21747 t25331)))
(.left true 654962158203125000000000000
(.left false 656250000000000000000000000
(.right false 707812500000000000000000000
(.stop 191 t21744 t25669)
(.stop 319 t21744 t25666))
(.right false 707812500000000000000000000
(.stop 191 t21745 t25669)
(.stop 255 t21745 t25666)))
(.left false 656250000000000000000000000
(.right false 707812500000000000000000000
(.stop 159 t21746 t25669)
(.stop 255 t21746 t25666))
(.right false 707812500000000000000000000
(.stop 159 t21747 t25669)
(.stop 191 t21747 t25666)))))))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.right true 201953125000000000000000000
(.stop 127 t21418 t25802)
(.stop 319 t21418 t25801))
(.left true 571202392578125000000000000
(.stop 191 t21471 t25329)
(.left false 718750000000000000000000000
(.stop 191 t25799 t25329)
(.stop 159 t25800 t25329))))
(.right true 220312500000000000000000000
(.left false 718750000000000000000000000
(.stop 159 t25795 t25336)
(.stop 159 t25796 t25336))
(.left true 654962158203125000000000000
(.left false 718750000000000000000000000
(.stop 191 t25803 t25329)
(.stop 191 t25804 t25329))
(.left false 718750000000000000000000000
(.stop 191 t25805 t25329)
(.stop 159 t25806 t25329)))))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.right true 201953125000000000000000000
(.stop 159 t21418 t25729)
(.left false 718750000000000000000000000
(.stop 159 t25807 t25728)
(.stop 159 t25808 t25728)))
(.left true 571202392578125000000000000
(.stop 255 t21471 t25330)
(.left false 718750000000000000000000000
(.stop 255 t25799 t25330)
(.stop 191 t25800 t25330))))
(.right true 220312500000000000000000000
(.left false 718750000000000000000000000
(.left true 654962158203125000000000000
(.stop 191 t25803 t25331)
(.stop 159 t25805 t25331))
(.left true 654962158203125000000000000
(.stop 159 t25804 t25331)
(.stop 159 t25806 t25331)))
(.left true 654962158203125000000000000
(.left false 718750000000000000000000000
(.right false 707812500000000000000000000
(.stop 159 t25803 t25669)
(.stop 191 t25803 t25666))
(.stop 191 t25804 t25330))
(.left false 718750000000000000000000000
(.stop 255 t25805 t25330)
(.stop 191 t25806 t25330))))))))
(.right true 176250000000000000000000000
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.right true 102812500000000000000000000
(.stop 95 t21420 t25176)
(.right false 660625000000000000000000000
(.stop 95 t21420 t25334)
(.stop 95 t21420 t25335)))
(.right true 102812500000000000000000000
(.stop 63 t21421 t25176)
(.stop 95 t21421 t25175)))
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t21422 t25176)
(.stop 63 t21423 t25176))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t21422 t25334)
(.stop 127 t21422 t25335))
(.stop 127 t21423 t25175))))
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.left false 656250000000000000000000000
(.left true 748028564453125000000000000
(.stop 159 t25809 t25153)
(.stop 95 t25810 t25153))
(.right true 220312500000000000000000000
(.stop 127 t21476 t25336)
(.stop 191 t21476 t25329)))
(.right true 220312500000000000000000000
(.left false 656250000000000000000000000
(.stop 191 t21475 t25331)
(.left true 748028564453125000000000000
(.stop 127 t25811 t25331)
(.stop 95 t25812 t25331)))
(.left false 656250000000000000000000000
(.left true 748028564453125000000000000
(.stop 191 t25809 t25330)
(.stop 127 t25810 t25330))
(.left true 748028564453125000000000000
(.stop 191 t25811 t25330)
(.stop 127 t25812 t25330)))))
(.right false 660625000000000000000000000
(.stop 95 t21421 t25153)
(.stop 127 t21421 t25154)))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.left false 718750000000000000000000000
(.stop 127 t21460 t25336)
(.stop 159 t21461 t25336))
(.left true 748028564453125000000000000
(.left false 718750000000000000000000000
(.stop 159 t25813 t25329)
(.stop 159 t25814 t25329))
(.stop 127 t21478 t25329)))
(.right true 220312500000000000000000000
(.left false 718750000000000000000000000
(.left true 748028564453125000000000000
(.stop 127 t25813 t25331)
(.stop 95 t25815 t25331))
(.stop 191 t21461 t25331))
(.left true 748028564453125000000000000
(.left false 718750000000000000000000000
(.stop 191 t25813 t25330)
(.stop 159 t25814 t25330))
(.stop 191 t21478 t25330))))
(.right false 660625000000000000000000000
(.stop 127 t21423 t25153)
(.right true 220312500000000000000000000
(.stop 95 t21423 t25331)
(.stop 127 t21423 t25330)))))))))
(.left false 625000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 562500000000000000000000000
(.stop 63 t21427 t25139)
(.stop 127 t21428 t25139))
(.stop 47 t21429 t25139))
(.left true 1147050781250000000000000000
(.left false 562500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t25816 t25142)
(.stop 47 t25817 t25142))
(.left true 1021411132812500000000000000
(.stop 95 t21479 t25142)
(.stop 47 t21480 t25142)))
(.stop 47 t21429 t25142)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 687500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t21481 t25139)
(.stop 47 t21482 t25139))
(.right true 176250000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t21483 t25141)
(.stop 47 t21484 t25141))
(.left true 1021411132812500000000000000
(.stop 95 t21483 t25140)
(.stop 47 t21484 t25140))))
(.stop 47 t21432 t25139))
(.left true 1147050781250000000000000000
(.left false 687500000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t21430 t25144)
(.left true 1021411132812500000000000000
(.stop 63 t21481 t25143)
(.stop 47 t21482 t25143)))
(.right true 176250000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t21483 t25144)
(.stop 47 t21484 t25144))
(.left true 1021411132812500000000000000
(.stop 95 t21483 t25143)
(.stop 47 t21484 t25143))))
(.stop 47 t21432 t25142)))))))
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.stop 127 t21485 t25129)
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t21486 t25156)
(.left false 812500000000000000000000000
(.stop 95 t21487 t25156)
(.stop 95 t21488 t25156)))
(.left true 402519531250000000000000000
(.stop 95 t21486 t25157)
(.left false 812500000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t21487 t25306)
(.right false 141562500000000000000000000
(.stop 95 t21487 t25378)
(.stop 95 t21487 t25379)))
(.right true 176250000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t21766 t25306)
(.stop 95 t21767 t25306))
(.right false 141562500000000000000000000
(.stop 95 t21488 t25378)
(.stop 95 t21488 t25379)))))))
(.left true 309453125000000000000000000
(.stop 127 t21491 t25129)
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t21492 t25156)
(.left false 937500000000000000000000000
(.stop 127 t21493 t25156)
(.left true 463012695312500000000000000
(.stop 95 t25818 t25156)
(.stop 95 t25819 t25156))))
(.left true 402519531250000000000000000
(.stop 127 t21492 t25157)
(.left false 937500000000000000000000000
(.right true 176250000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t25820 t25306)
(.stop 95 t25821 t25306))
(.right false 141562500000000000000000000
(.stop 95 t21493 t25378)
(.stop 95 t21493 t25379)))
(.right true 176250000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t25818 t25306)
(.stop 95 t25819 t25306))
(.right false 141562500000000000000000000
(.stop 95 t21494 t25378)
(.stop 95 t21494 t25379))))))))
(.left false 875000000000000000000000000
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 159 t21485 t25133)
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t21486 t25308)
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t21487 t25314)
(.stop 95 t21487 t25313))
(.right true 102812500000000000000000000
(.stop 95 t21488 t25314)
(.stop 127 t21488 t25313))))
(.left true 402519531250000000000000000
(.stop 127 t21486 t25307)
(.left false 812500000000000000000000000
(.right false 235937500000000000000000000
(.stop 95 t21487 t25311)
(.stop 127 t21487 t25312))
(.right false 235937500000000000000000000
(.stop 127 t21488 t25311)
(.stop 127 t21488 t25312))))))
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t21485 t25138)
(.left true 402519531250000000000000000
(.stop 127 t21486 t25138)
(.right true 102812500000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t21487 t25318)
(.stop 95 t21488 t25318))
(.left false 812500000000000000000000000
(.stop 127 t21487 t25317)
(.stop 127 t21488 t25317)))))
(.left true 309453125000000000000000000
(.stop 95 t21485 t25137)
(.left true 402519531250000000000000000
(.right false 330312500000000000000000000
(.stop 95 t21486 t25403)
(.stop 127 t21486 t25404))
(.left false 812500000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t21487 t25403)
(.left true 463012695312500000000000000
(.stop 95 t21635 t25404)
(.stop 127 t21636 t25404)))
(.right false 330312500000000000000000000
(.stop 159 t21488 t25403)
(.stop 159 t21488 t25404)))))))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 191 t21491 t25133)
(.right true 176250000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t21492 t25308)
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t21493 t25314)
(.stop 159 t21493 t25313))
(.right true 102812500000000000000000000
(.stop 95 t21494 t25314)
(.left true 463012695312500000000000000
(.stop 95 t25818 t25313)
(.stop 95 t25819 t25313)))))
(.left true 402519531250000000000000000
(.stop 159 t21492 t25307)
(.left false 937500000000000000000000000
(.right false 235937500000000000000000000
(.stop 127 t21493 t25311)
(.stop 127 t21493 t25312))
(.right false 235937500000000000000000000
(.stop 127 t21494 t25311)
(.stop 127 t21494 t25312))))))
(.right true 176250000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t21491 t25138)
(.left true 402519531250000000000000000
(.stop 127 t21492 t25138)
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t21493 t25318)
(.stop 95 t21494 t25318))
(.left false 937500000000000000000000000
(.stop 127 t21493 t25317)
(.stop 127 t21494 t25317)))))
(.left true 309453125000000000000000000
(.stop 95 t21491 t25137)
(.left true 402519531250000000000000000
(.right false 330312500000000000000000000
(.stop 95 t21492 t25403)
(.stop 127 t21492 t25404))
(.left false 937500000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t21493 t25403)
(.stop 159 t21493 t25404))
(.right false 330312500000000000000000000
(.stop 127 t21494 t25403)
(.stop 159 t21494 t25404)))))))))
(.left true 905078125000000000000000000
(.left false 875000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t21501 t25156)
(.stop 95 t21502 t25156))
(.left true 611918945312500000000000000
(.stop 127 t21503 t25156)
(.left false 843750000000000000000000000
(.stop 95 t21504 t25156)
(.stop 95 t21505 t25156))))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.stop 95 t21501 t25421)
(.stop 127 t21501 t25422))
(.right false 141562500000000000000000000
(.stop 95 t21502 t25421)
(.stop 127 t21502 t25422)))
(.left true 611918945312500000000000000
(.right true 176250000000000000000000000
(.right false 141562500000000000000000000
(.stop 95 t21503 t25380)
(.stop 95 t21503 t25381))
(.right false 141562500000000000000000000
(.stop 95 t21503 t25378)
(.stop 95 t21503 t25379)))
(.right false 141562500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t21504 t25421)
(.stop 95 t21505 t25421))
(.right true 176250000000000000000000000
(.stop 127 t21508 t25381)
(.stop 127 t21508 t25379))))))
(.left false 812500000000000000000000000
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t21510 t25156)
(.stop 63 t21511 t25156))
(.left true 798051757812500000000000000
(.right false 141562500000000000000000000
(.stop 95 t21510 t25421)
(.stop 95 t21510 t25422))
(.stop 63 t21511 t25157)))
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.left false 843750000000000000000000000
(.stop 95 t21512 t25156)
(.stop 95 t21513 t25156))
(.stop 95 t21514 t25156))
(.left true 798051757812500000000000000
(.right false 141562500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t21512 t25421)
(.stop 95 t21513 t25421))
(.left false 843750000000000000000000000
(.stop 95 t21512 t25422)
(.right true 176250000000000000000000000
(.stop 95 t21513 t25381)
(.stop 95 t21513 t25379))))
(.left false 843750000000000000000000000
(.stop 95 t21515 t25157)
(.stop 95 t21516 t25157))))))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 812500000000000000000000000
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.stop 95 t21501 t25314)
(.stop 95 t21501 t25313))
(.right true 102812500000000000000000000
(.stop 95 t21502 t25314)
(.stop 95 t21502 t25313)))
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.stop 95 t21501 t25311)
(.stop 127 t21501 t25312))
(.right false 235937500000000000000000000
(.stop 95 t21502 t25311)
(.stop 95 t21502 t25312))))
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.stop 95 t21503 t25314)
(.right false 235937500000000000000000000
(.stop 95 t21503 t25407)
(.stop 95 t21503 t25408)))
(.right true 102812500000000000000000000
(.stop 95 t21508 t25314)
(.right false 235937500000000000000000000
(.stop 95 t21508 t25407)
(.stop 95 t21508 t25408))))
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.stop 127 t21503 t25311)
(.stop 127 t21503 t25312))
(.right false 235937500000000000000000000
(.stop 127 t21508 t25311)
(.stop 159 t21508 t25312)))))
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.stop 95 t21501 t25318)
(.stop 127 t21501 t25317))
(.right true 102812500000000000000000000
(.stop 95 t21502 t25318)
(.stop 95 t21502 t25317)))
(.right true 102812500000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t21503 t25318)
(.stop 127 t21508 t25318))
(.left true 611918945312500000000000000
(.stop 127 t21503 t25317)
(.left false 843750000000000000000000000
(.stop 95 t21504 t25317)
(.stop 127 t21505 t25317)))))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t21501 t25403)
(.stop 127 t21501 t25404))
(.right false 330312500000000000000000000
(.stop 127 t21502 t25403)
(.stop 127 t21502 t25404)))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t21503 t25403)
(.stop 127 t21503 t25404))
(.right false 330312500000000000000000000
(.stop 191 t21508 t25403)
(.left false 843750000000000000000000000
(.stop 127 t21504 t25404)
(.stop 127 t21505 t25404)))))))
(.right false 283125000000000000000000000
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t21510 t25314)
(.stop 95 t21510 t25313))
(.right false 235937500000000000000000000
(.stop 95 t21510 t25311)
(.stop 95 t21510 t25312)))
(.right true 176250000000000000000000000
(.stop 95 t21511 t25308)
(.stop 95 t21511 t25307)))
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t21519 t25314)
(.left false 843750000000000000000000000
(.stop 95 t21512 t25313)
(.stop 95 t21513 t25313)))
(.right false 235937500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t21512 t25311)
(.stop 95 t21513 t25311))
(.stop 255 t21519 t25312)))
(.right true 176250000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t21515 t25308)
(.stop 95 t21516 t25308))
(.stop 191 t21514 t25307))))
(.left false 812500000000000000000000000
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.right true 102812500000000000000000000
(.stop 95 t21510 t25318)
(.stop 95 t21510 t25317))
(.stop 95 t21511 t25138))
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.stop 127 t21510 t25403)
(.stop 127 t21510 t25404))
(.stop 95 t21511 t25137)))
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.right true 102812500000000000000000000
(.stop 127 t21519 t25318)
(.left false 843750000000000000000000000
(.stop 95 t21512 t25317)
(.stop 127 t21513 t25317)))
(.right true 102812500000000000000000000
(.stop 95 t21514 t25318)
(.stop 95 t21514 t25317)))
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.stop 255 t21519 t25403)
(.left false 843750000000000000000000000
(.stop 95 t21512 t25404)
(.stop 127 t21513 t25404)))
(.stop 191 t21514 t25137)))))))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.stop 95 t21520 t25375)
(.stop 95 t21520 t25376))
(.left false 906250000000000000000000000
(.right false 47187500000000000000000000
(.stop 95 t21523 t25375)
(.stop 95 t21523 t25376))
(.right false 47187500000000000000000000
(.stop 95 t21524 t25375)
(.left true 654962158203125000000000000
(.stop 95 t21525 t25376)
(.stop 95 t21526 t25376)))))
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.stop 95 t21527 t25375)
(.left false 968750000000000000000000000
(.stop 95 t21538 t25376)
(.stop 95 t21539 t25376)))
(.left false 968750000000000000000000000
(.right false 47187500000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t21528 t25375)
(.stop 95 t21529 t25375))
(.left true 654962158203125000000000000
(.stop 95 t21528 t25376)
(.stop 95 t21529 t25376)))
(.right false 47187500000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t21532 t25375)
(.stop 95 t21540 t25375))
(.left true 654962158203125000000000000
(.stop 95 t21532 t25376)
(.right true 176250000000000000000000000
(.stop 95 t21540 t25396)
(.stop 95 t21540 t25395)))))))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right true 176250000000000000000000000
(.right false 141562500000000000000000000
(.stop 95 t21520 t25380)
(.left false 906250000000000000000000000
(.stop 95 t25822 t25381)
(.stop 95 t25823 t25381)))
(.right false 141562500000000000000000000
(.stop 95 t21520 t25378)
(.stop 127 t21520 t25379)))
(.right true 176250000000000000000000000
(.left false 906250000000000000000000000
(.right false 141562500000000000000000000
(.stop 95 t21523 t25380)
(.stop 95 t21523 t25381))
(.right false 141562500000000000000000000
(.stop 95 t21524 t25380)
(.left true 654962158203125000000000000
(.stop 95 t21525 t25381)
(.stop 95 t21526 t25381))))
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t21523 t25378)
(.stop 95 t21524 t25378))
(.left false 906250000000000000000000000
(.stop 95 t21523 t25379)
(.stop 127 t21524 t25379)))))
(.left true 611918945312500000000000000
(.right true 176250000000000000000000000
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t21538 t25380)
(.stop 95 t21539 t25380))
(.left false 968750000000000000000000000
(.stop 95 t21538 t25381)
(.stop 95 t21539 t25381)))
(.right false 141562500000000000000000000
(.stop 127 t21527 t25378)
(.stop 127 t21527 t25379)))
(.right true 176250000000000000000000000
(.left false 968750000000000000000000000
(.right false 141562500000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t21528 t25380)
(.stop 95 t21529 t25380))
(.left true 654962158203125000000000000
(.stop 95 t21528 t25381)
(.stop 127 t21529 t25381)))
(.right false 141562500000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t21532 t25380)
(.right true 102812500000000000000000000
(.stop 95 t21540 t25401)
(.stop 95 t21540 t25400)))
(.right true 102812500000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t21532 t25398)
(.stop 95 t21540 t25398))
(.left true 654962158203125000000000000
(.stop 95 t21532 t25397)
(.stop 95 t21540 t25397)))))
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t21528 t25378)
(.stop 95 t21529 t25378))
(.left true 654962158203125000000000000
(.stop 95 t21532 t25378)
(.stop 127 t21540 t25378)))
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t21528 t25379)
(.stop 95 t21529 t25379))
(.left true 654962158203125000000000000
(.stop 95 t21532 t25379)
(.stop 127 t21540 t25379))))))))
(.left false 937500000000000000000000000
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.left false 906250000000000000000000000
(.right false 47187500000000000000000000
(.stop 95 t21554 t25375)
(.stop 95 t21554 t25376))
(.right false 47187500000000000000000000
(.stop 95 t21555 t25375)
(.left true 748028564453125000000000000
(.stop 95 t21549 t25376)
(.stop 95 t21550 t25376))))
(.left false 906250000000000000000000000
(.stop 95 t21551 t25156)
(.stop 95 t21601 t25156)))
(.left true 798051757812500000000000000
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t21547 t25421)
(.stop 95 t21548 t25421))
(.left true 748028564453125000000000000
(.stop 95 t21549 t25421)
(.stop 95 t21550 t25421)))
(.left false 906250000000000000000000000
(.right true 176250000000000000000000000
(.stop 95 t21554 t25381)
(.stop 95 t21554 t25379))
(.right true 176250000000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t21549 t25381)
(.stop 95 t21550 t25381))
(.stop 127 t21555 t25379))))
(.left false 906250000000000000000000000
(.right false 141562500000000000000000000
(.stop 95 t21551 t25421)
(.stop 95 t21551 t25422))
(.right false 141562500000000000000000000
(.stop 95 t21601 t25421)
(.stop 127 t21601 t25422)))))
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.left false 968750000000000000000000000
(.right false 47187500000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t21556 t25375)
(.stop 95 t21557 t25375))
(.left true 748028564453125000000000000
(.stop 95 t21556 t25376)
(.stop 95 t21557 t25376)))
(.right false 47187500000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t21583 t25375)
(.stop 95 t21602 t25375))
(.left true 748028564453125000000000000
(.right true 176250000000000000000000000
(.stop 95 t21583 t25396)
(.stop 95 t21583 t25395))
(.left false 984375000000000000000000000
(.stop 95 t21568 t25376)
(.stop 95 t21582 t25376)))))
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t21575 t25156)
(.stop 95 t21576 t25156))
(.left true 850401611328125000000000000
(.right false 47187500000000000000000000
(.stop 95 t21588 t25375)
(.stop 95 t21588 t25376))
(.stop 95 t21581 t25156))))
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.left false 968750000000000000000000000
(.right false 141562500000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t21556 t25380)
(.stop 95 t21557 t25380))
(.left true 748028564453125000000000000
(.stop 127 t21556 t25381)
(.stop 95 t21557 t25381)))
(.right false 141562500000000000000000000
(.left true 748028564453125000000000000
(.right true 102812500000000000000000000
(.stop 95 t21583 t25401)
(.stop 95 t21583 t25400))
(.right true 102812500000000000000000000
(.stop 95 t21602 t25401)
(.stop 95 t21602 t25400)))
(.left true 748028564453125000000000000
(.right true 102812500000000000000000000
(.stop 95 t21583 t25398)
(.stop 95 t21583 t25397))
(.right true 102812500000000000000000000
(.stop 95 t21602 t25398)
(.stop 95 t21602 t25397)))))
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t21556 t25378)
(.stop 95 t21557 t25378))
(.left true 748028564453125000000000000
(.stop 127 t21583 t25378)
(.stop 95 t21602 t25378)))
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t21556 t25379)
(.stop 95 t21557 t25379))
(.left true 748028564453125000000000000
(.stop 127 t21583 t25379)
(.stop 95 t21602 t25379)))))
(.left false 968750000000000000000000000
(.right false 141562500000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t21575 t25421)
(.stop 95 t21576 t25421))
(.left true 850401611328125000000000000
(.stop 95 t21575 t25422)
(.stop 95 t21576 t25422)))
(.right false 141562500000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t21588 t25421)
(.stop 95 t21581 t25421))
(.right true 176250000000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t21588 t25381)
(.stop 95 t21581 t25381))
(.left true 850401611328125000000000000
(.stop 95 t21588 t25379)
(.stop 95 t21581 t25379)))))))))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 937500000000000000000000000
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.stop 127 t21520 t25314)
(.right false 235937500000000000000000000
(.stop 95 t21520 t25407)
(.stop 95 t21520 t25408)))
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t21523 t25314)
(.left true 654962158203125000000000000
(.stop 95 t21525 t25314)
(.stop 95 t21526 t25314)))
(.right false 235937500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t21523 t25407)
(.stop 95 t21524 t25407))
(.left false 906250000000000000000000000
(.stop 95 t21523 t25408)
(.stop 95 t21524 t25408)))))
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.stop 127 t21520 t25311)
(.stop 127 t21520 t25312))
(.right false 235937500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t21523 t25311)
(.stop 127 t21524 t25311))
(.left false 906250000000000000000000000
(.stop 127 t21523 t25312)
(.stop 127 t21524 t25312)))))
(.right true 176250000000000000000000000
(.left true 611918945312500000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t21538 t25314)
(.stop 95 t21539 t25314))
(.right false 235937500000000000000000000
(.stop 95 t21527 t25407)
(.stop 127 t21527 t25408)))
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t21528 t25314)
(.stop 127 t21529 t25314))
(.left true 654962158203125000000000000
(.stop 95 t21532 t25314)
(.right false 235937500000000000000000000
(.stop 95 t21540 t25491)
(.stop 95 t21540 t25492))))
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t21589 t25407)
(.left true 654962158203125000000000000
(.stop 95 t21532 t25407)
(.stop 95 t21540 t25407)))
(.left false 968750000000000000000000000
(.stop 127 t21589 t25408)
(.stop 159 t21590 t25408)))))
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.stop 127 t21527 t25311)
(.stop 127 t21527 t25312))
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t21589 t25311)
(.left true 654962158203125000000000000
(.stop 95 t21532 t25311)
(.stop 127 t21540 t25311)))
(.left false 968750000000000000000000000
(.stop 159 t21589 t25312)
(.stop 159 t21590 t25312))))))
(.right true 176250000000000000000000000
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t21520 t25318)
(.left false 906250000000000000000000000
(.stop 95 t21523 t25318)
(.left true 654962158203125000000000000
(.stop 95 t21525 t25318)
(.stop 95 t21526 t25318))))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 95 t21520 t25413)
(.stop 127 t21520 t25414))
(.left false 906250000000000000000000000
(.stop 159 t21523 t25317)
(.right false 330312500000000000000000000
(.stop 127 t21524 t25413)
(.stop 127 t21524 t25414)))))
(.right true 102812500000000000000000000
(.left true 611918945312500000000000000
(.left false 968750000000000000000000000
(.stop 95 t21538 t25318)
(.stop 95 t21539 t25318))
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t21528 t25318)
(.stop 127 t21529 t25318))
(.right true 55078125000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t21532 t25416)
(.stop 95 t21540 t25416))
(.left true 654962158203125000000000000
(.stop 95 t21532 t25415)
(.stop 95 t21540 t25415)))))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t21527 t25413)
(.stop 127 t21527 t25414))
(.left false 968750000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t21589 t25413)
(.stop 127 t21589 t25414))
(.right false 330312500000000000000000000
(.stop 127 t21590 t25413)
(.stop 127 t21590 t25414))))))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t21520 t25403)
(.stop 159 t21520 t25404))
(.right false 330312500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t21523 t25403)
(.stop 127 t21524 t25403))
(.left false 906250000000000000000000000
(.stop 127 t21523 t25404)
(.stop 159 t21524 t25404))))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 159 t21527 t25403)
(.stop 159 t21527 t25404))
(.right false 330312500000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t21589 t25403)
(.stop 159 t21590 t25403))
(.right true 220312500000000000000000000
(.stop 255 t21648 t25495)
(.stop 159 t21648 t25494)))))))
(.right false 283125000000000000000000000
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t21554 t25314)
(.left true 748028564453125000000000000
(.stop 95 t21549 t25314)
(.stop 95 t21550 t25314)))
(.left false 906250000000000000000000000
(.right false 235937500000000000000000000
(.stop 95 t21554 t25407)
(.stop 95 t21554 t25408))
(.right false 235937500000000000000000000
(.stop 95 t21555 t25407)
(.stop 95 t21555 t25408))))
(.right false 235937500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t21554 t25311)
(.stop 127 t21555 t25311))
(.left false 906250000000000000000000000
(.stop 127 t21554 t25312)
(.stop 127 t21555 t25312))))
(.right true 176250000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t21551 t25308)
(.right true 102812500000000000000000000
(.stop 95 t21601 t25314)
(.stop 95 t21601 t25313)))
(.right false 235937500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t21551 t25311)
(.stop 95 t21601 t25311))
(.stop 159 t21659 t25312))))
(.left true 798051757812500000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t21556 t25314)
(.stop 95 t21557 t25314))
(.left true 748028564453125000000000000
(.right false 235937500000000000000000000
(.stop 95 t21583 t25491)
(.stop 127 t21583 t25492))
(.right false 235937500000000000000000000
(.stop 95 t21602 t25491)
(.stop 127 t21602 t25492))))
(.left false 968750000000000000000000000
(.right false 235937500000000000000000000
(.stop 127 t21603 t25407)
(.stop 127 t21603 t25408))
(.right false 235937500000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t21583 t25407)
(.stop 95 t21602 t25407))
(.left true 748028564453125000000000000
(.stop 95 t21583 t25408)
(.stop 95 t21602 t25408)))))
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t21556 t25311)
(.stop 95 t21557 t25311))
(.left true 748028564453125000000000000
(.stop 127 t21583 t25311)
(.stop 127 t21602 t25311)))
(.left false 968750000000000000000000000
(.stop 159 t21603 t25312)
(.stop 159 t21604 t25312))))
(.right true 176250000000000000000000000
(.left false 968750000000000000000000000
(.right true 102812500000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t21575 t25314)
(.stop 95 t21576 t25314))
(.left true 850401611328125000000000000
(.stop 95 t21575 t25313)
(.stop 95 t21576 t25313)))
(.right true 102812500000000000000000000
(.left true 850401611328125000000000000
(.stop 127 t21588 t25314)
(.stop 95 t21581 t25314))
(.left true 850401611328125000000000000
(.right false 235937500000000000000000000
(.stop 95 t21588 t25407)
(.stop 95 t21588 t25408))
(.stop 95 t21581 t25313))))
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t21605 t25311)
(.stop 127 t21606 t25311))
(.left false 968750000000000000000000000
(.stop 95 t21605 t25312)
(.stop 127 t21606 t25312))))))
(.left false 937500000000000000000000000
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t21554 t25318)
(.left true 748028564453125000000000000
(.stop 95 t21549 t25318)
(.stop 95 t21550 t25318)))
(.left false 906250000000000000000000000
(.stop 127 t21554 t25317)
(.left true 748028564453125000000000000
(.stop 127 t21549 t25317)
(.stop 95 t21550 t25317))))
(.right true 102812500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t21551 t25318)
(.stop 95 t21601 t25318))
(.left false 906250000000000000000000000
(.stop 95 t21551 t25317)
(.stop 95 t21601 t25317))))
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t21554 t25403)
(.stop 127 t21555 t25403))
(.left false 906250000000000000000000000
(.stop 127 t21554 t25404)
(.stop 127 t21555 t25404)))
(.left false 906250000000000000000000000
(.stop 127 t21551 t25137)
(.right false 330312500000000000000000000
(.stop 95 t21601 t25403)
(.stop 95 t21601 t25404)))))
(.right true 176250000000000000000000000
(.left true 798051757812500000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 127 t21556 t25318)
(.stop 127 t21557 t25318))
(.left true 748028564453125000000000000
(.right true 55078125000000000000000000
(.stop 95 t21583 t25416)
(.stop 95 t21583 t25415))
(.right true 55078125000000000000000000
(.stop 95 t21602 t25416)
(.stop 95 t21602 t25415))))
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 159 t21556 t25317)
(.stop 127 t21557 t25317))
(.left true 748028564453125000000000000
(.right false 330312500000000000000000000
(.stop 95 t21583 t25413)
(.stop 127 t21583 t25414))
(.right false 330312500000000000000000000
(.stop 95 t21602 t25413)
(.stop 95 t21602 t25414)))))
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t21575 t25318)
(.stop 95 t21576 t25318))
(.left true 850401611328125000000000000
(.right true 55078125000000000000000000
(.stop 95 t21588 t25416)
(.stop 95 t21588 t25415))
(.stop 95 t21581 t25318)))
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t21575 t25317)
(.stop 95 t21576 t25317))
(.left true 850401611328125000000000000
(.stop 127 t21588 t25317)
(.stop 95 t21581 t25317)))))
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t21603 t25403)
(.stop 159 t21604 t25403))
(.left false 968750000000000000000000000
(.stop 159 t21603 t25404)
(.stop 159 t21604 t25404)))
(.left false 968750000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t21605 t25403)
(.stop 127 t21605 t25404))
(.right false 330312500000000000000000000
(.stop 127 t21606 t25403)
(.stop 127 t21606 t25404))))))))))
(.left false 875000000000000000000000000
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.left false 812500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t21615 t25129)
(.stop 47 t21616 t25129))
(.left true 1021411132812500000000000000
(.stop 63 t21617 t25129)
(.stop 47 t21618 t25129)))
(.left false 812500000000000000000000000
(.right false 283125000000000000000000000
(.stop 95 t21619 t25133)
(.left true 1021411132812500000000000000
(.stop 63 t21615 t25134)
(.stop 47 t21616 t25134)))
(.right false 283125000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t21617 t25133)
(.stop 47 t21618 t25133))
(.left true 1021411132812500000000000000
(.stop 95 t21617 t25134)
(.stop 47 t21618 t25134)))))
(.right false 188750000000000000000000000
(.stop 63 t21772 t25129)
(.left false 812500000000000000000000000
(.stop 47 t21620 t25131)
(.stop 47 t21621 t25131))))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.right false 94375000000000000000000000
(.stop 63 t21622 t25156)
(.stop 95 t21622 t25157))
(.stop 63 t21625 t25129))
(.left true 1021411132812500000000000000
(.right false 94375000000000000000000000
(.left false 968750000000000000000000000
(.stop 63 t21626 t25156)
(.stop 95 t21627 t25156))
(.left false 968750000000000000000000000
(.stop 95 t21626 t25157)
(.stop 95 t21627 t25157)))
(.stop 95 t21630 t25129)))
(.left false 937500000000000000000000000
(.right false 283125000000000000000000000
(.left true 1021411132812500000000000000
(.right true 176250000000000000000000000
(.stop 95 t21622 t25308)
(.stop 95 t21622 t25307))
(.stop 63 t21625 t25133))
(.left true 1021411132812500000000000000
(.right true 176250000000000000000000000
(.stop 95 t21622 t25138)
(.stop 95 t21622 t25137))
(.stop 63 t21625 t25134)))
(.right false 283125000000000000000000000
(.left true 1021411132812500000000000000
(.right true 176250000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t21626 t25308)
(.stop 95 t21627 t25308))
(.left false 968750000000000000000000000
(.stop 95 t21626 t25307)
(.stop 95 t21627 t25307)))
(.stop 63 t21630 t25133))
(.left true 1021411132812500000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.stop 127 t21681 t25318)
(.stop 95 t21681 t25317))
(.stop 127 t21681 t25137))
(.stop 127 t21630 t25134)))))
(.right false 188750000000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t21631 t25129)
(.stop 63 t21632 t25129))
(.left false 937500000000000000000000000
(.stop 63 t21631 t25131)
(.left true 1281997070312500000000000000
(.stop 63 t21633 t25131)
(.stop 47 t21634 t25131))))))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.right true 176250000000000000000000000
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t21485 t25150)
(.stop 95 t21485 t25149))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t21486 t25150)
(.left false 812500000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t21487 t25327)
(.stop 95 t21487 t25328))
(.right false 471875000000000000000000000
(.stop 95 t21488 t25327)
(.stop 95 t21488 t25328))))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t21486 t25261)
(.left false 812500000000000000000000000
(.stop 127 t21487 t25261)
(.stop 127 t21488 t25261)))
(.left true 402519531250000000000000000
(.stop 95 t21486 t25262)
(.left false 812500000000000000000000000
(.stop 127 t21487 t25262)
(.stop 127 t21488 t25262))))))
(.right true 102812500000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t21491 t25150)
(.left true 402519531250000000000000000
(.stop 95 t21492 t25150)
(.left false 937500000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t21493 t25327)
(.stop 95 t21493 t25328))
(.right false 471875000000000000000000000
(.stop 95 t21494 t25327)
(.stop 127 t21494 t25328)))))
(.left true 309453125000000000000000000
(.stop 95 t21491 t25149)
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t21492 t25261)
(.left false 937500000000000000000000000
(.stop 127 t21493 t25261)
(.stop 127 t21494 t25261)))
(.left true 402519531250000000000000000
(.stop 95 t21492 t25262)
(.left false 937500000000000000000000000
(.stop 127 t21493 t25262)
(.stop 127 t21494 t25262)))))))
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 127 t21485 t25145)
(.stop 127 t21485 t25146))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.stop 127 t21486 t25514)
(.stop 159 t21486 t25513))
(.left false 812500000000000000000000000
(.right true 220312500000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t21635 t25514)
(.stop 127 t21636 t25514))
(.left true 463012695312500000000000000
(.stop 127 t21635 t25513)
(.stop 127 t21636 t25513)))
(.right true 220312500000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t21766 t25514)
(.stop 127 t21767 t25514))
(.left true 463012695312500000000000000
(.stop 127 t21766 t25513)
(.stop 127 t21767 t25513)))))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.stop 127 t21486 t25324)
(.stop 159 t21486 t25323))
(.right true 220312500000000000000000000
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t21635 t25324)
(.stop 127 t21636 t25324))
(.stop 319 t21488 t25324))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21635 t25323)
(.stop 159 t21636 t25323))
(.left true 463012695312500000000000000
(.stop 127 t21766 t25323)
(.stop 127 t21767 t25323)))))))
(.right false 471875000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t21491 t25145)
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.stop 127 t21492 t25514)
(.stop 127 t21492 t25513))
(.left false 937500000000000000000000000
(.right true 220312500000000000000000000
(.stop 255 t21493 t25514)
(.stop 255 t21493 t25513))
(.right true 220312500000000000000000000
(.stop 159 t21494 t25514)
(.stop 159 t21494 t25513)))))
(.left true 309453125000000000000000000
(.stop 127 t21491 t25146)
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.stop 127 t21492 t25324)
(.stop 127 t21492 t25323))
(.right true 220312500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t21493 t25324)
(.stop 159 t21494 t25324))
(.left false 937500000000000000000000000
(.stop 159 t21493 t25323)
(.stop 159 t21494 t25323))))))))
(.right true 176250000000000000000000000
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right true 102812500000000000000000000
(.stop 95 t21485 t25176)
(.stop 95 t21485 t25175))
(.right true 102812500000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t21486 t25176)
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.stop 95 t21487 t25523)
(.stop 95 t21487 t25524))
(.right true 55078125000000000000000000
(.stop 95 t21488 t25528)
(.stop 95 t21488 t25531))))
(.left true 402519531250000000000000000
(.stop 127 t21486 t25175)
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t21487 t25334)
(.stop 127 t21487 t25335))
(.right false 660625000000000000000000000
(.stop 127 t21488 t25334)
(.stop 127 t21488 t25335))))))
(.right true 102812500000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t21491 t25176)
(.left true 402519531250000000000000000
(.stop 95 t21492 t25176)
(.left false 937500000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t21493 t25528)
(.stop 95 t21493 t25531))
(.right true 55078125000000000000000000
(.stop 95 t21494 t25528)
(.stop 95 t21494 t25531)))))
(.left true 309453125000000000000000000
(.stop 95 t21491 t25175)
(.left true 402519531250000000000000000
(.stop 127 t21492 t25175)
(.left false 937500000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t21493 t25334)
(.stop 127 t21493 t25335))
(.right false 660625000000000000000000000
(.stop 127 t21494 t25334)
(.stop 127 t21494 t25335)))))))
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t21485 t25170)
(.stop 159 t21485 t25169))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t21486 t25336)
(.stop 127 t21486 t25331))
(.right false 660625000000000000000000000
(.stop 159 t21486 t25329)
(.stop 127 t21486 t25330)))
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21635 t25336)
(.stop 127 t21636 t25336))
(.stop 255 t21488 t25336))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21635 t25331)
(.stop 127 t21636 t25331))
(.stop 255 t21488 t25331)))
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21635 t25329)
(.stop 159 t21636 t25329))
(.left true 463012695312500000000000000
(.stop 127 t21766 t25329)
(.stop 127 t21767 t25329)))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21635 t25330)
(.stop 159 t21636 t25330))
(.left true 463012695312500000000000000
(.stop 127 t21766 t25330)
(.stop 127 t21767 t25330)))))))
(.left true 309453125000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t21491 t25170)
(.stop 127 t21491 t25169))
(.left true 402519531250000000000000000
(.right true 220312500000000000000000000
(.stop 359 t21492 t25170)
(.right false 660625000000000000000000000
(.stop 127 t21492 t25329)
(.stop 127 t21492 t25330)))
(.right true 220312500000000000000000000
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t21493 t25336)
(.stop 159 t21494 t25336))
(.left false 937500000000000000000000000
(.stop 159 t21493 t25331)
(.stop 159 t21494 t25331)))
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t21493 t25329)
(.stop 127 t21494 t25329))
(.left false 937500000000000000000000000
(.stop 159 t21493 t25330)
(.stop 127 t21494 t25330)))))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 875000000000000000000000000
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 471875000000000000000000000
(.stop 95 t21501 t25327)
(.stop 95 t21501 t25328))
(.right false 471875000000000000000000000
(.stop 95 t21502 t25327)
(.stop 95 t21502 t25328)))
(.left true 611918945312500000000000000
(.right false 471875000000000000000000000
(.stop 95 t21503 t25327)
(.stop 95 t21503 t25328))
(.right false 471875000000000000000000000
(.stop 127 t21508 t25327)
(.stop 127 t21508 t25328))))
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t21501 t25261)
(.stop 127 t21502 t25261))
(.left true 611918945312500000000000000
(.stop 127 t21503 t25261)
(.left false 843750000000000000000000000
(.stop 95 t21504 t25261)
(.stop 127 t21505 t25261))))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t21501 t25262)
(.stop 127 t21502 t25262))
(.left true 611918945312500000000000000
(.stop 127 t21503 t25262)
(.left false 843750000000000000000000000
(.stop 127 t21504 t25262)
(.stop 127 t21505 t25262))))))
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t21501 t25514)
(.right false 424687500000000000000000000
(.stop 127 t21501 t25790)
(.stop 127 t21501 t25791)))
(.right true 220312500000000000000000000
(.stop 255 t21502 t25514)
(.right false 424687500000000000000000000
(.stop 127 t21502 t25790)
(.stop 127 t21502 t25791))))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 191 t21503 t25514)
(.right false 424687500000000000000000000
(.stop 127 t21503 t25790)
(.stop 127 t21503 t25791)))
(.right true 220312500000000000000000000
(.right false 424687500000000000000000000
(.stop 127 t21508 t25824)
(.stop 159 t21508 t25792))
(.right false 424687500000000000000000000
(.stop 127 t21508 t25790)
(.stop 159 t21508 t25791)))))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 255 t21501 t25324)
(.right false 519062500000000000000000000
(.stop 159 t21501 t25720)
(.stop 159 t21501 t25721)))
(.right true 220312500000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t25825 t25324)
(.stop 127 t25826 t25324))
(.left true 654962158203125000000000000
(.stop 191 t21667 t25323)
(.stop 191 t21668 t25323))))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 191 t21503 t25324)
(.stop 255 t21503 t25323))
(.right true 220312500000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t21504 t25324)
(.stop 159 t21505 t25324))
(.right false 519062500000000000000000000
(.stop 159 t21508 t25720)
(.stop 191 t21508 t25721)))))))
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.stop 95 t21510 t25327)
(.stop 95 t21510 t25328))
(.stop 95 t21511 t25150))
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.stop 127 t21510 t25261)
(.stop 127 t21510 t25262))
(.right false 471875000000000000000000000
(.stop 95 t21511 t25261)
(.stop 95 t21511 t25262))))
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.stop 127 t21519 t25327)
(.stop 127 t21519 t25328))
(.right false 471875000000000000000000000
(.stop 95 t21514 t25327)
(.stop 95 t21514 t25328)))
(.right false 471875000000000000000000000
(.left true 798051757812500000000000000
(.left false 843750000000000000000000000
(.stop 95 t21512 t25261)
(.stop 127 t21513 t25261))
(.stop 95 t21514 t25261))
(.left true 798051757812500000000000000
(.left false 843750000000000000000000000
(.stop 95 t21512 t25262)
(.stop 127 t21513 t25262))
(.stop 95 t21514 t25262)))))
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.left false 781250000000000000000000000
(.stop 127 t21643 t25145)
(.stop 255 t21644 t25145))
(.stop 95 t21511 t25145))
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t21512 t25514)
(.stop 159 t21513 t25514))
(.right false 424687500000000000000000000
(.stop 127 t21519 t25790)
(.stop 159 t21519 t25791)))
(.left false 843750000000000000000000000
(.stop 95 t21515 t25145)
(.stop 127 t21516 t25145))))
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.left false 781250000000000000000000000
(.stop 127 t21643 t25324)
(.stop 127 t21644 t25324))
(.left false 781250000000000000000000000
(.stop 159 t21643 t25323)
(.stop 159 t21644 t25323)))
(.stop 127 t21511 t25146))
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t21512 t25324)
(.stop 127 t21513 t25324))
(.left false 843750000000000000000000000
(.stop 159 t21512 t25323)
(.stop 159 t21513 t25323)))
(.right true 220312500000000000000000000
(.stop 127 t21514 t25324)
(.stop 127 t21514 t25323)))))))
(.right true 176250000000000000000000000
(.left true 700332031250000000000000000
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 471875000000000000000000000
(.stop 127 t21520 t25327)
(.right true 55078125000000000000000000
(.stop 95 t21520 t25522)
(.stop 95 t21520 t25521)))
(.right false 471875000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t21523 t25327)
(.right true 55078125000000000000000000
(.stop 95 t21524 t25520)
(.stop 95 t21524 t25519)))
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t21523 t25522)
(.stop 95 t21524 t25522))
(.stop 159 t21645 t25521))))
(.left true 611918945312500000000000000
(.right false 471875000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t21527 t25520)
(.stop 95 t21527 t25519))
(.right true 55078125000000000000000000
(.stop 95 t21527 t25522)
(.stop 95 t21527 t25521)))
(.right false 471875000000000000000000000
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t21589 t25520)
(.stop 127 t21589 t25519))
(.right true 55078125000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t21532 t25520)
(.stop 95 t21540 t25520))
(.stop 127 t21590 t25519)))
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t21589 t25522)
(.left true 654962158203125000000000000
(.stop 95 t21532 t25522)
(.stop 95 t21540 t25522)))
(.left false 968750000000000000000000000
(.stop 95 t21589 t25521)
(.stop 127 t21590 t25521))))))
(.left false 937500000000000000000000000
(.right false 471875000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t21520 t25261)
(.left false 906250000000000000000000000
(.stop 127 t21523 t25261)
(.right true 143203125000000000000000000
(.stop 127 t21524 t25518)
(.stop 127 t21524 t25517))))
(.left true 611918945312500000000000000
(.stop 127 t21520 t25262)
(.left false 906250000000000000000000000
(.stop 127 t21523 t25262)
(.stop 159 t21524 t25262))))
(.right false 471875000000000000000000000
(.left true 611918945312500000000000000
(.right true 143203125000000000000000000
(.stop 95 t21527 t25518)
(.stop 127 t21527 t25517))
(.left false 968750000000000000000000000
(.right true 143203125000000000000000000
(.stop 127 t21589 t25518)
(.stop 127 t21589 t25517))
(.right true 143203125000000000000000000
(.stop 127 t21590 t25518)
(.stop 127 t21590 t25517))))
(.left true 611918945312500000000000000
(.stop 159 t21527 t25262)
(.left false 968750000000000000000000000
(.right true 143203125000000000000000000
(.stop 95 t21589 t25535)
(.stop 127 t21589 t25534))
(.right true 143203125000000000000000000
(.stop 127 t21590 t25535)
(.stop 127 t21590 t25534)))))))
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t21554 t25327)
(.left true 748028564453125000000000000
(.stop 95 t21549 t25327)
(.stop 95 t21550 t25327)))
(.left false 906250000000000000000000000
(.stop 95 t21554 t25328)
(.right true 55078125000000000000000000
(.stop 95 t21555 t25522)
(.stop 95 t21555 t25521))))
(.right false 471875000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t21551 t25327)
(.stop 95 t21601 t25327))
(.left false 906250000000000000000000000
(.stop 95 t21551 t25328)
(.stop 95 t21601 t25328))))
(.right false 471875000000000000000000000
(.left true 798051757812500000000000000
(.left false 906250000000000000000000000
(.stop 127 t21554 t25261)
(.left true 748028564453125000000000000
(.stop 127 t21549 t25261)
(.stop 127 t21550 t25261)))
(.left false 906250000000000000000000000
(.stop 95 t21551 t25261)
(.stop 127 t21601 t25261)))
(.left true 798051757812500000000000000
(.left false 906250000000000000000000000
(.stop 127 t21554 t25262)
(.stop 127 t21555 t25262))
(.left false 906250000000000000000000000
(.stop 95 t21551 t25262)
(.stop 127 t21601 t25262)))))
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 471875000000000000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.right true 55078125000000000000000000
(.stop 95 t21556 t25520)
(.stop 95 t21556 t25519))
(.stop 159 t21557 t25327))
(.left true 748028564453125000000000000
(.right true 55078125000000000000000000
(.stop 95 t21583 t25520)
(.stop 95 t21583 t25519))
(.right true 55078125000000000000000000
(.stop 95 t21602 t25520)
(.stop 95 t21602 t25519))))
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.stop 127 t21603 t25522)
(.stop 95 t21603 t25521))
(.right true 55078125000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t21583 t25522)
(.stop 95 t21602 t25522))
(.stop 127 t21604 t25521))))
(.right false 471875000000000000000000000
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t21575 t25327)
(.stop 95 t21576 t25327))
(.left true 850401611328125000000000000
(.right true 55078125000000000000000000
(.stop 95 t21588 t25520)
(.stop 95 t21588 t25519))
(.stop 95 t21581 t25327)))
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t21575 t25328)
(.stop 95 t21576 t25328))
(.left true 850401611328125000000000000
(.right true 55078125000000000000000000
(.stop 95 t21588 t25522)
(.stop 95 t21588 t25521))
(.stop 95 t21581 t25328)))))
(.right false 471875000000000000000000000
(.left true 798051757812500000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 127 t21556 t25261)
(.stop 127 t21557 t25261))
(.left true 748028564453125000000000000
(.stop 127 t21583 t25261)
(.stop 127 t21602 t25261)))
(.left false 968750000000000000000000000
(.stop 127 t21605 t25261)
(.left true 850401611328125000000000000
(.stop 127 t21588 t25261)
(.stop 95 t21581 t25261))))
(.left true 798051757812500000000000000
(.left false 968750000000000000000000000
(.stop 159 t21603 t25262)
(.left true 748028564453125000000000000
(.stop 127 t21583 t25262)
(.stop 127 t21602 t25262)))
(.left false 968750000000000000000000000
(.stop 127 t21605 t25262)
(.stop 127 t21606 t25262)))))))
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 319 t21520 t25514)
(.stop 191 t21520 t25513))
(.right true 220312500000000000000000000
(.right false 424687500000000000000000000
(.stop 159 t21645 t25824)
(.stop 159 t21645 t25792))
(.right false 424687500000000000000000000
(.stop 159 t21645 t25790)
(.stop 159 t21645 t25791))))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 191 t21527 t25514)
(.stop 159 t21527 t25513))
(.right true 220312500000000000000000000
(.right false 424687500000000000000000000
(.stop 159 t21648 t25824)
(.stop 159 t21648 t25792))
(.right false 424687500000000000000000000
(.stop 159 t21648 t25790)
(.stop 159 t21648 t25791)))))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 191 t21520 t25324)
(.stop 159 t21520 t25323))
(.right true 220312500000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t21523 t25324)
(.stop 159 t21524 t25324))
(.right false 519062500000000000000000000
(.stop 159 t21645 t25720)
(.stop 159 t21645 t25721))))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 159 t21527 t25324)
(.stop 159 t21527 t25323))
(.right true 220312500000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t21589 t25324)
(.stop 159 t21590 t25324))
(.stop 191 t21648 t25323)))))
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t21554 t25514)
(.stop 159 t21555 t25514))
(.right false 424687500000000000000000000
(.stop 159 t21657 t25790)
(.stop 159 t21657 t25791)))
(.left false 906250000000000000000000000
(.stop 127 t21551 t25145)
(.right true 220312500000000000000000000
(.stop 127 t21601 t25514)
(.stop 127 t21601 t25513))))
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.left false 968750000000000000000000000
(.stop 191 t21603 t25514)
(.stop 159 t21604 t25514))
(.right false 424687500000000000000000000
(.stop 127 t21658 t25790)
(.stop 127 t21658 t25791)))
(.left false 968750000000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t21605 t25514)
(.stop 127 t21605 t25513))
(.right true 220312500000000000000000000
(.stop 127 t21606 t25514)
(.stop 127 t21606 t25513)))))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t21554 t25324)
(.stop 159 t21555 t25324))
(.left false 906250000000000000000000000
(.stop 159 t21554 t25323)
(.stop 127 t21555 t25323)))
(.right true 220312500000000000000000000
(.stop 159 t21659 t25324)
(.stop 159 t21659 t25323)))
(.left true 798051757812500000000000000
(.right true 220312500000000000000000000
(.left false 968750000000000000000000000
(.stop 159 t21603 t25324)
(.stop 127 t21604 t25324))
(.stop 191 t21658 t25323))
(.right true 220312500000000000000000000
(.stop 255 t21660 t25324)
(.stop 159 t21660 t25323))))))))
(.left false 875000000000000000000000000
(.left true 700332031250000000000000000
(.right true 176250000000000000000000000
(.right true 102812500000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 660625000000000000000000000
(.stop 95 t21501 t25523)
(.stop 95 t21501 t25524))
(.right false 660625000000000000000000000
(.stop 95 t21502 t25523)
(.stop 95 t21502 t25524)))
(.left true 611918945312500000000000000
(.right false 660625000000000000000000000
(.stop 95 t21503 t25523)
(.stop 95 t21503 t25524))
(.right false 660625000000000000000000000
(.stop 127 t21508 t25523)
(.stop 127 t21508 t25524))))
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t21501 t25334)
(.stop 127 t21502 t25334))
(.left true 611918945312500000000000000
(.stop 127 t21501 t25335)
(.stop 127 t21502 t25335)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t21503 t25334)
(.right true 143203125000000000000000000
(.stop 95 t21508 t25543)
(.stop 127 t21508 t25542)))
(.left true 611918945312500000000000000
(.stop 127 t21503 t25335)
(.stop 191 t21508 t25335)))))
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.right true 201953125000000000000000000
(.stop 127 t21501 t25802)
(.stop 159 t21501 t25801))
(.left true 571202392578125000000000000
(.stop 159 t25827 t25329)
(.stop 191 t25828 t25329)))
(.right true 220312500000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t25825 t25336)
(.stop 159 t25826 t25336))
(.left true 654962158203125000000000000
(.stop 255 t21667 t25329)
(.stop 255 t21668 t25329))))
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.right true 201953125000000000000000000
(.stop 127 t21501 t25729)
(.stop 159 t21501 t25728))
(.left true 571202392578125000000000000
(.stop 159 t25827 t25330)
(.stop 191 t25828 t25330)))
(.right true 220312500000000000000000000
(.right true 201953125000000000000000000
(.stop 159 t21502 t25729)
(.stop 255 t21502 t25728))
(.left true 654962158203125000000000000
(.left false 781250000000000000000000000
(.stop 159 t25829 t25330)
(.stop 159 t25830 t25330))
(.left false 781250000000000000000000000
(.stop 159 t25831 t25330)
(.stop 159 t25832 t25330))))))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.right true 220312500000000000000000000
(.stop 191 t21503 t25336)
(.stop 191 t21503 t25329))
(.right true 220312500000000000000000000
(.right true 201953125000000000000000000
(.stop 127 t21508 t25802)
(.stop 159 t21508 t25801))
(.left true 654962158203125000000000000
(.stop 191 t21768 t25329)
(.stop 191 t21769 t25329))))
(.right true 220312500000000000000000000
(.left true 611918945312500000000000000
(.stop 191 t21503 t25331)
(.right true 201953125000000000000000000
(.stop 127 t21508 t25729)
(.stop 159 t21508 t25728)))
(.left true 611918945312500000000000000
(.stop 191 t21503 t25330)
(.left true 654962158203125000000000000
(.stop 191 t21768 t25330)
(.stop 191 t21769 t25330)))))))
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t21510 t25523)
(.stop 95 t21510 t25524))
(.stop 95 t21511 t25176))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 127 t21510 t25334)
(.stop 127 t21510 t25335))
(.right false 660625000000000000000000000
(.stop 95 t21511 t25334)
(.stop 95 t21511 t25335))))
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.stop 127 t21519 t25523)
(.stop 127 t21519 t25524))
(.right false 660625000000000000000000000
(.stop 95 t21514 t25523)
(.stop 95 t21514 t25524)))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t21512 t25334)
(.stop 127 t21513 t25334))
(.stop 159 t21519 t25335))
(.right false 660625000000000000000000000
(.stop 95 t21514 t25334)
(.stop 95 t21514 t25335)))))
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t21643 t25336)
(.stop 127 t21644 t25336))
(.left true 748028564453125000000000000
(.stop 255 t21770 t25329)
(.stop 159 t21771 t25329)))
(.right true 220312500000000000000000000
(.left false 781250000000000000000000000
(.stop 159 t21643 t25331)
(.stop 159 t21644 t25331))
(.left true 748028564453125000000000000
(.stop 255 t21770 t25330)
(.stop 191 t21771 t25330))))
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t21511 t25336)
(.stop 127 t21511 t25329))
(.right true 220312500000000000000000000
(.stop 127 t21511 t25331)
(.stop 159 t21511 t25330))))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.left false 843750000000000000000000000
(.stop 127 t21512 t25336)
(.stop 159 t21513 t25336))
(.left true 748028564453125000000000000
(.stop 159 t25833 t25329)
(.stop 159 t25834 t25329)))
(.right true 220312500000000000000000000
(.left false 843750000000000000000000000
(.stop 159 t21512 t25331)
(.stop 159 t21513 t25331))
(.left true 748028564453125000000000000
(.stop 191 t25833 t25330)
(.stop 159 t25834 t25330))))
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 127 t21514 t25336)
(.stop 159 t21514 t25329))
(.right true 220312500000000000000000000
(.stop 127 t21514 t25331)
(.stop 159 t21514 t25330)))))))
(.right true 176250000000000000000000000
(.left true 700332031250000000000000000
(.right true 102812500000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t21520 t25532)
(.stop 95 t21520 t25526))
(.right true 55078125000000000000000000
(.stop 95 t21520 t25533)
(.stop 95 t21520 t25527)))
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t21523 t25532)
(.stop 95 t21524 t25532))
(.stop 127 t21645 t25526))
(.right true 55078125000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t21523 t25533)
(.stop 95 t21524 t25533))
(.stop 127 t21645 t25527))))
(.left true 611918945312500000000000000
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t21527 t25532)
(.stop 95 t21527 t25526))
(.right true 55078125000000000000000000
(.stop 95 t21527 t25533)
(.stop 95 t21527 t25527)))
(.right false 660625000000000000000000000
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t21589 t25532)
(.left true 654962158203125000000000000
(.stop 95 t21532 t25532)
(.stop 95 t21540 t25532)))
(.left false 968750000000000000000000000
(.stop 95 t21589 t25526)
(.stop 95 t21590 t25526)))
(.right true 55078125000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t21589 t25533)
(.left true 654962158203125000000000000
(.stop 95 t21532 t25533)
(.stop 95 t21540 t25533)))
(.left false 968750000000000000000000000
(.stop 95 t21589 t25527)
(.stop 95 t21590 t25527))))))
(.left false 937500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t21520 t25334)
(.right true 143203125000000000000000000
(.stop 127 t21645 t25543)
(.stop 127 t21645 t25542)))
(.left true 611918945312500000000000000
(.stop 127 t21520 t25335)
(.right true 143203125000000000000000000
(.stop 127 t21645 t25530)
(.stop 127 t21645 t25529))))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t21527 t25334)
(.right true 143203125000000000000000000
(.stop 127 t21648 t25543)
(.stop 127 t21648 t25542)))
(.left true 611918945312500000000000000
(.stop 127 t21527 t25335)
(.right true 143203125000000000000000000
(.stop 127 t21648 t25530)
(.stop 127 t21648 t25529))))))
(.left false 937500000000000000000000000
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t21554 t25523)
(.right true 55078125000000000000000000
(.stop 95 t21555 t25532)
(.stop 95 t21555 t25526)))
(.left false 906250000000000000000000000
(.stop 127 t21554 t25524)
(.right true 55078125000000000000000000
(.stop 95 t21555 t25533)
(.stop 95 t21555 t25527))))
(.right false 660625000000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t21551 t25523)
(.stop 95 t21601 t25523))
(.left false 906250000000000000000000000
(.stop 95 t21551 t25524)
(.stop 127 t21601 t25524))))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t21554 t25334)
(.stop 127 t21555 t25334))
(.left false 906250000000000000000000000
(.stop 127 t21554 t25335)
(.stop 127 t21555 t25335)))
(.right false 660625000000000000000000000
(.stop 191 t21659 t25334)
(.stop 127 t21659 t25335))))
(.right true 102812500000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.stop 127 t21603 t25532)
(.stop 95 t21603 t25526))
(.right true 55078125000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t21583 t25532)
(.stop 95 t21602 t25532))
(.stop 95 t21604 t25526)))
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t21556 t25533)
(.stop 95 t21557 t25533))
(.stop 95 t21603 t25527))
(.right true 55078125000000000000000000
(.left true 748028564453125000000000000
(.stop 127 t21583 t25533)
(.stop 127 t21602 t25533))
(.stop 95 t21604 t25527))))
(.right false 660625000000000000000000000
(.left false 968750000000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t21575 t25523)
(.stop 95 t21576 t25523))
(.left true 850401611328125000000000000
(.right true 55078125000000000000000000
(.stop 95 t21588 t25532)
(.stop 95 t21588 t25526))
(.stop 95 t21581 t25523)))
(.left false 968750000000000000000000000
(.right true 55078125000000000000000000
(.stop 95 t21605 t25533)
(.stop 95 t21605 t25527))
(.right true 55078125000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t21588 t25533)
(.stop 95 t21581 t25533))
(.stop 95 t21606 t25527)))))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t21603 t25334)
(.stop 127 t21604 t25334))
(.left false 968750000000000000000000000
(.stop 127 t21603 t25335)
(.stop 127 t21604 t25335)))
(.right false 660625000000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t21605 t25334)
(.stop 127 t21606 t25334))
(.left false 968750000000000000000000000
(.stop 127 t21605 t25335)
(.stop 127 t21606 t25335)))))))
(.left true 700332031250000000000000000
(.right true 220312500000000000000000000
(.left false 937500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t21520 t25336)
(.right true 201953125000000000000000000
(.stop 127 t21645 t25802)
(.stop 159 t21645 t25801)))
(.left true 611918945312500000000000000
(.stop 159 t21520 t25331)
(.right true 201953125000000000000000000
(.stop 127 t21645 t25729)
(.stop 159 t21645 t25728))))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t21527 t25336)
(.stop 255 t21648 t25336))
(.left true 611918945312500000000000000
(.stop 127 t21527 t25331)
(.stop 191 t21648 t25331))))
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t21520 t25329)
(.stop 255 t21645 t25329))
(.left true 611918945312500000000000000
(.stop 127 t21527 t25329)
(.stop 159 t21648 t25329)))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t21520 t25330)
(.stop 255 t21645 t25330))
(.left true 611918945312500000000000000
(.stop 127 t21527 t25330)
(.stop 159 t21648 t25330)))))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.left false 906250000000000000000000000
(.stop 159 t21554 t25336)
(.stop 127 t21555 t25336))
(.stop 191 t21657 t25329))
(.right true 220312500000000000000000000
(.stop 255 t21657 t25331)
(.stop 191 t21657 t25330)))
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 159 t21659 t25336)
(.stop 159 t21659 t25329))
(.right true 220312500000000000000000000
(.stop 159 t21659 t25331)
(.stop 159 t21659 t25330))))
(.left true 798051757812500000000000000
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 191 t21658 t25336)
(.stop 159 t21658 t25329))
(.right true 220312500000000000000000000
(.stop 159 t21658 t25331)
(.stop 159 t21658 t25330)))
(.right false 660625000000000000000000000
(.right true 220312500000000000000000000
(.stop 159 t21660 t25336)
(.stop 159 t21660 t25329))
(.right true 220312500000000000000000000
(.stop 159 t21660 t25331)
(.stop 159 t21660 t25330)))))))))
(.left false 875000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 812500000000000000000000000
(.right true 176250000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t21615 t25141)
(.stop 47 t21616 t25141))
(.left true 1021411132812500000000000000
(.stop 127 t21615 t25140)
(.stop 47 t21616 t25140)))
(.right true 176250000000000000000000000
(.left true 1021411132812500000000000000
(.right false 471875000000000000000000000
(.stop 95 t21617 t25356)
(.stop 95 t21617 t25357))
(.stop 63 t21618 t25141))
(.right false 471875000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t21617 t25145)
(.stop 47 t21618 t25145))
(.left true 1021411132812500000000000000
(.stop 95 t21617 t25146)
(.stop 63 t21618 t25146)))))
(.left false 812500000000000000000000000
(.stop 47 t21620 t25139)
(.stop 63 t21621 t25139)))
(.left true 1147050781250000000000000000
(.right true 176250000000000000000000000
(.left false 812500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t21615 t25144)
(.stop 47 t21616 t25144))
(.left true 1021411132812500000000000000
(.right true 102812500000000000000000000
(.stop 63 t21617 t25176)
(.stop 95 t21617 t25175))
(.stop 63 t21618 t25144)))
(.left false 812500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t21615 t25143)
(.stop 63 t21616 t25143))
(.left true 1021411132812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t21617 t25153)
(.stop 95 t21617 t25154))
(.stop 63 t21618 t25143))))
(.left false 812500000000000000000000000
(.stop 47 t21620 t25142)
(.stop 63 t21621 t25142))))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 937500000000000000000000000
(.right true 176250000000000000000000000
(.left true 1021411132812500000000000000
(.right false 471875000000000000000000000
(.stop 127 t21622 t25356)
(.right true 102812500000000000000000000
(.stop 95 t21622 t25328)
(.stop 95 t21622 t25262)))
(.stop 95 t21625 t25141))
(.right false 471875000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t21622 t25145)
(.stop 63 t21625 t25145))
(.left true 1021411132812500000000000000
(.stop 95 t21622 t25146)
(.stop 63 t21625 t25146))))
(.right true 176250000000000000000000000
(.left true 1021411132812500000000000000
(.right true 102812500000000000000000000
(.right false 471875000000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t21626 t25327)
(.stop 95 t21627 t25327))
(.left false 968750000000000000000000000
(.stop 95 t21626 t25328)
(.stop 95 t21627 t25328)))
(.right false 471875000000000000000000000
(.stop 95 t21681 t25261)
(.stop 95 t21681 t25262)))
(.right false 471875000000000000000000000
(.stop 95 t21630 t25356)
(.stop 95 t21630 t25357)))
(.right false 471875000000000000000000000
(.left true 1021411132812500000000000000
(.stop 127 t21681 t25145)
(.stop 63 t21630 t25145))
(.left true 1021411132812500000000000000
(.stop 127 t21681 t25146)
(.stop 63 t21630 t25146)))))
(.left false 937500000000000000000000000
(.left true 1281997070312500000000000000
(.stop 63 t21682 t25139)
(.stop 47 t21683 t25139))
(.left true 1281997070312500000000000000
(.stop 159 t21633 t25139)
(.stop 47 t21634 t25139))))
(.left true 1147050781250000000000000000
(.right true 176250000000000000000000000
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.right true 102812500000000000000000000
(.stop 95 t21622 t25176)
(.stop 127 t21622 t25175))
(.stop 95 t21625 t25144))
(.left true 1021411132812500000000000000
(.right true 102812500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t21626 t25176)
(.right false 660625000000000000000000000
(.stop 95 t21627 t25523)
(.stop 95 t21627 t25524)))
(.right false 660625000000000000000000000
(.stop 95 t21681 t25334)
(.stop 95 t21681 t25335)))
(.right true 102812500000000000000000000
(.stop 95 t21630 t25176)
(.stop 95 t21630 t25175))))
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t21622 t25153)
(.stop 95 t21622 t25154))
(.stop 95 t21625 t25143))
(.left true 1021411132812500000000000000
(.right false 660625000000000000000000000
(.stop 127 t21681 t25153)
(.stop 127 t21681 t25154))
(.stop 95 t21630 t25143))))
(.left false 937500000000000000000000000
(.left true 1281997070312500000000000000
(.stop 63 t21682 t25142)
(.stop 47 t21683 t25142))
(.right true 176250000000000000000000000
(.left true 1281997070312500000000000000
(.stop 63 t21633 t25144)
(.stop 47 t21634 t25144))
(.stop 63 t21632 t25143))))))))))
(.left false 750000000000000000000000000
(.left true 2915312500000000000000000000
(.left true 2096328125000000000000000000
(.left false 625000000000000000000000000
(.right false 377500000000000000000000000
(.stop 31 t21684 t25228)
(.left true 1742675781250000000000000000
(.stop 31 t21685 t25285)
(.stop 23 t21686 t25285)))
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.stop 31 t21687 t25228)
(.stop 23 t21688 t25228))
(.left true 1742675781250000000000000000
(.stop 47 t21687 t25285)
(.stop 23 t21688 t25285))))
(.left false 625000000000000000000000000
(.stop 31 t21689 t25287)
(.right false 377500000000000000000000000
(.stop 23 t21690 t25228)
(.stop 23 t21690 t25285))))
(.left true 3883203125000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t21691 t25287)
(.stop 23 t21692 t25287))
(.left false 625000000000000000000000000
(.stop 15 t21693 t25287)
(.stop 15 t21694 t25287))))
(.left true 2915312500000000000000000000
(.left false 875000000000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.stop 47 t21695 t25228)
(.stop 23 t21696 t25228))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.stop 31 t21695 t25139)
(.stop 47 t21695 t25142))
(.stop 31 t21696 t25285)))
(.right false 377500000000000000000000000
(.stop 23 t21697 t25228)
(.stop 31 t21697 t25285)))
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.left false 937500000000000000000000000
(.stop 31 t21698 t25228)
(.stop 47 t21699 t25228))
(.stop 31 t21700 t25228))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.stop 63 t21773 t25139)
(.left false 937500000000000000000000000
(.stop 31 t21698 t25142)
(.stop 47 t21699 t25142)))
(.stop 47 t21700 t25285)))
(.right false 377500000000000000000000000
(.left true 2487207031250000000000000000
(.stop 23 t21701 t25228)
(.stop 23 t21702 t25228))
(.left true 2487207031250000000000000000
(.stop 23 t21701 t25285)
(.stop 23 t21702 t25285)))))
(.left false 875000000000000000000000000
(.left true 3883203125000000000000000000
(.stop 23 t21703 t25287)
(.stop 23 t21704 t25287))
(.left true 3883203125000000000000000000
(.left true 3380644531250000000000000000
(.stop 23 t21705 t25287)
(.stop 15 t21706 t25287))
(.left true 4422988281250000000000000000
(.stop 15 t21707 t25287)
(.stop 15 t21708 t25287))))))))

theorem tree01_ok : Route.test 92 359 61104327457315 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1426250000000000000000000000
(.left false 250000000000000000000000000
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t21241 t25184)
(.left true 309453125000000000000000000
(.stop 63 t21245 t25184)
(.stop 63 t21709 t25184)))
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t21243 t25185)
(.stop 63 t21243 t25186))
(.right false 283125000000000000000000000
(.stop 63 t21244 t25185)
(.stop 63 t21244 t25186)))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.stop 63 t21245 t25185)
(.stop 95 t21245 t25186))
(.right false 283125000000000000000000000
(.stop 95 t21709 t25185)
(.left true 402519531250000000000000000
(.stop 63 t21246 t25186)
(.stop 63 t21247 t25186))))))
(.left true 905078125000000000000000000
(.left false 125000000000000000000000000
(.right false 188750000000000000000000000
(.stop 47 t21248 t25184)
(.stop 63 t21248 t25573))
(.right false 188750000000000000000000000
(.stop 47 t21249 t25184)
(.left true 700332031250000000000000000
(.stop 47 t21250 t25573)
(.stop 47 t21251 t25573))))
(.left false 125000000000000000000000000
(.stop 47 t21252 t25574)
(.stop 47 t21254 t25574))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t21243 t25193)
(.left false 62500000000000000000000000
(.stop 95 t21712 t25194)
(.stop 95 t21713 t25194)))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.stop 63 t21257 t25193)
(.stop 63 t21258 t25193))
(.left true 402519531250000000000000000
(.stop 127 t21257 t25194)
(.stop 63 t21258 t25194))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t21263 t25193)
(.stop 95 t21264 t25193))
(.left false 187500000000000000000000000
(.stop 95 t21263 t25194)
(.stop 191 t21264 t25194)))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t21259 t25193)
(.stop 95 t21260 t25193))
(.left false 187500000000000000000000000
(.stop 95 t21259 t25194)
(.stop 127 t21260 t25194)))
(.right false 471875000000000000000000000
(.stop 95 t21247 t25193)
(.left false 187500000000000000000000000
(.stop 63 t21261 t25194)
(.stop 95 t21262 t25194))))))
(.left false 125000000000000000000000000
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t21712 t25201)
(.left true 253613281250000000000000000
(.stop 95 t25835 t25201)
(.stop 95 t25836 t25201)))
(.left false 62500000000000000000000000
(.left true 253613281250000000000000000
(.stop 95 t25837 t25202)
(.stop 95 t25838 t25202))
(.left true 253613281250000000000000000
(.stop 95 t25835 t25202)
(.right false 707812500000000000000000000
(.stop 95 t25836 t25839)
(.left false 93750000000000000000000000
(.stop 95 t25840 t25841)
(.stop 95 t25842 t25841))))))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t21714 t25201)
(.stop 127 t21715 t25201))
(.left false 62500000000000000000000000
(.left true 351333007812500000000000000
(.stop 95 t25843 t25202)
(.stop 95 t25844 t25202))
(.left true 351333007812500000000000000
(.right false 707812500000000000000000000
(.stop 95 t25845 t25839)
(.stop 95 t25845 t25841))
(.right false 707812500000000000000000000
(.stop 95 t25846 t25839)
(.stop 95 t25846 t25841)))))
(.right false 660625000000000000000000000
(.left false 62500000000000000000000000
(.stop 63 t25847 t25201)
(.stop 95 t25848 t25201))
(.left false 62500000000000000000000000
(.stop 95 t25847 t25202)
(.left true 463012695312500000000000000
(.stop 95 t25849 t25202)
(.stop 63 t25850 t25202))))))
(.left true 309453125000000000000000000
(.left false 187500000000000000000000000
(.right false 660625000000000000000000000
(.left false 156250000000000000000000000
(.stop 127 t25851 t25201)
(.left true 253613281250000000000000000
(.stop 95 t25852 t25201)
(.stop 127 t25853 t25201)))
(.left false 156250000000000000000000000
(.left true 253613281250000000000000000
(.stop 95 t25854 t25202)
(.right false 707812500000000000000000000
(.stop 95 t25855 t25839)
(.stop 127 t25855 t25841)))
(.left true 253613281250000000000000000
(.stop 95 t25852 t25202)
(.right false 707812500000000000000000000
(.stop 127 t25853 t25839)
(.stop 127 t25853 t25841)))))
(.right false 660625000000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t25856 t25201)
(.left false 218750000000000000000000000
(.stop 127 t25857 t25201)
(.stop 127 t25858 t25201)))
(.left false 218750000000000000000000000
(.left true 253613281250000000000000000
(.stop 95 t25859 t25202)
(.right false 707812500000000000000000000
(.stop 127 t25857 t25839)
(.stop 159 t25857 t25841)))
(.left true 253613281250000000000000000
(.stop 95 t25860 t25202)
(.right false 707812500000000000000000000
(.stop 127 t25858 t25839)
(.stop 159 t25858 t25841))))))
(.left true 402519531250000000000000000
(.left false 187500000000000000000000000
(.right false 660625000000000000000000000
(.left true 351333007812500000000000000
(.stop 95 t25861 t25201)
(.stop 95 t25862 t25201))
(.left true 351333007812500000000000000
(.left false 156250000000000000000000000
(.right false 707812500000000000000000000
(.stop 95 t25863 t25839)
(.stop 95 t25863 t25841))
(.right false 707812500000000000000000000
(.stop 95 t25864 t25839)
(.stop 127 t25864 t25841)))
(.left false 156250000000000000000000000
(.right false 707812500000000000000000000
(.stop 95 t25865 t25839)
(.stop 95 t25865 t25841))
(.right false 707812500000000000000000000
(.stop 95 t25866 t25839)
(.stop 127 t25866 t25841)))))
(.right false 660625000000000000000000000
(.left true 351333007812500000000000000
(.left false 218750000000000000000000000
(.stop 95 t25867 t25201)
(.stop 127 t25868 t25201))
(.left false 218750000000000000000000000
(.stop 95 t25869 t25201)
(.stop 127 t25870 t25201)))
(.left true 351333007812500000000000000
(.left false 218750000000000000000000000
(.right false 707812500000000000000000000
(.stop 95 t25867 t25839)
(.right true 247500000000000000000000000
(.stop 95 t25867 t25871)
(.stop 127 t25867 t25872)))
(.right false 707812500000000000000000000
(.stop 127 t25868 t25839)
(.right true 247500000000000000000000000
(.stop 95 t25868 t25871)
(.stop 191 t25868 t25872))))
(.left false 218750000000000000000000000
(.right false 707812500000000000000000000
(.stop 95 t25869 t25839)
(.left true 375762939453125000000000000
(.stop 127 t25873 t25841)
(.stop 127 t25874 t25841)))
(.right false 707812500000000000000000000
(.stop 127 t25870 t25839)
(.left true 375762939453125000000000000
(.right true 247500000000000000000000000
(.stop 95 t25875 t25871)
(.stop 159 t25875 t25872))
(.right true 247500000000000000000000000
(.stop 95 t25876 t25871)
(.stop 159 t25876 t25872))))))))
(.left false 187500000000000000000000000
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t25877 t25201)
(.stop 63 t25878 t25201))
(.left true 463012695312500000000000000
(.left false 156250000000000000000000000
(.stop 95 t25879 t25202)
(.right false 707812500000000000000000000
(.stop 95 t25880 t25839)
(.stop 95 t25880 t25841)))
(.stop 95 t25878 t25202)))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t25637 t25201)
(.stop 95 t25638 t25201))
(.left true 463012695312500000000000000
(.left false 218750000000000000000000000
(.right false 707812500000000000000000000
(.stop 95 t25881 t25839)
(.left true 431602783203125000000000000
(.stop 95 t25882 t25841)
(.stop 95 t25883 t25841)))
(.right false 707812500000000000000000000
(.stop 95 t25884 t25839)
(.left true 431602783203125000000000000
(.right true 247500000000000000000000000
(.stop 95 t25885 t25871)
(.stop 127 t25885 t25872))
(.stop 95 t25886 t25841))))
(.left false 218750000000000000000000000
(.stop 95 t25887 t25202)
(.right false 707812500000000000000000000
(.stop 95 t25888 t25839)
(.stop 95 t25888 t25841))))))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.left true 700332031250000000000000000
(.stop 63 t21265 t25575)
(.stop 47 t21266 t25575))
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.stop 63 t21250 t25193)
(.stop 95 t21250 t25194))
(.stop 47 t21251 t25575)))
(.left false 125000000000000000000000000
(.left true 700332031250000000000000000
(.right false 660625000000000000000000000
(.stop 63 t21265 t25201)
(.stop 63 t21265 t25202))
(.stop 47 t21266 t25217))
(.left true 700332031250000000000000000
(.left false 187500000000000000000000000
(.right false 660625000000000000000000000
(.stop 63 t21267 t25201)
(.stop 63 t21267 t25202))
(.right false 660625000000000000000000000
(.stop 63 t21268 t25201)
(.left true 611918945312500000000000000
(.stop 63 t25645 t25202)
(.stop 63 t25646 t25202))))
(.left false 187500000000000000000000000
(.stop 47 t21273 t25217)
(.stop 63 t21274 t25217)))))
(.right false 566250000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t21252 t25575)
(.stop 47 t21254 t25575))
(.left false 125000000000000000000000000
(.stop 47 t21252 t25217)
(.left true 1147050781250000000000000000
(.stop 47 t21275 t25217)
(.stop 31 t21276 t25217)))))))
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.left true 309453125000000000000000000
(.stop 63 t21277 t25184)
(.left true 402519531250000000000000000
(.stop 63 t21279 t25184)
(.stop 63 t21280 t25184)))
(.left true 309453125000000000000000000
(.right false 283125000000000000000000000
(.stop 95 t21277 t25185)
(.left false 312500000000000000000000000
(.stop 95 t21290 t25186)
(.stop 95 t21291 t25186)))
(.right false 283125000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t21279 t25185)
(.stop 63 t21280 t25185))
(.left true 402519531250000000000000000
(.left false 312500000000000000000000000
(.stop 63 t21281 t25186)
(.stop 95 t21282 t25186))
(.left false 312500000000000000000000000
(.stop 63 t21283 t25186)
(.stop 63 t21284 t25186))))))
(.right false 188750000000000000000000000
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t21285 t25187)
(.stop 63 t21285 t25188))
(.right false 94375000000000000000000000
(.stop 95 t25889 t25187)
(.left true 402519531250000000000000000
(.stop 63 t21286 t25188)
(.stop 63 t21287 t25188))))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.stop 127 t21285 t25185)
(.left true 402519531250000000000000000
(.stop 95 t21286 t25185)
(.left false 437500000000000000000000000
(.stop 63 t21288 t25185)
(.stop 63 t21289 t25185))))
(.left true 309453125000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t21306 t25186)
(.stop 127 t21307 t25186))
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.stop 95 t21296 t25186)
(.stop 127 t21297 t25186))
(.left false 437500000000000000000000000
(.stop 95 t21288 t25186)
(.stop 95 t21289 t25186)))))))
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.stop 47 t21320 t25184)
(.stop 47 t21321 t25184))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.stop 63 t21320 t25185)
(.stop 95 t21320 t25186))
(.stop 47 t21321 t25573)))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.left false 437500000000000000000000000
(.stop 47 t21326 t25184)
(.stop 63 t21327 t25184))
(.stop 63 t21325 t25184))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t21326 t25185)
(.stop 63 t21327 t25185))
(.left false 437500000000000000000000000
(.stop 63 t21326 t25186)
(.stop 95 t21327 t25186)))
(.left false 437500000000000000000000000
(.stop 47 t21328 t25573)
(.stop 95 t21329 t25573)))))
(.left false 375000000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t21330 t25574)
(.stop 31 t21331 t25574))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.stop 47 t21332 t25184)
(.stop 47 t21332 t25573))
(.stop 31 t21333 t25574)))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 375000000000000000000000000
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t21290 t25193)
(.stop 127 t21291 t25193))
(.left false 312500000000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t25890 t25194)
(.stop 127 t25891 t25194))
(.left true 253613281250000000000000000
(.stop 127 t25892 t25194)
(.stop 159 t25893 t25194))))
(.left true 402519531250000000000000000
(.right false 471875000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t21281 t25193)
(.stop 95 t21282 t25193))
(.left false 312500000000000000000000000
(.left true 351333007812500000000000000
(.stop 127 t25647 t25194)
(.stop 95 t25648 t25194))
(.left true 351333007812500000000000000
(.stop 127 t21717 t25194)
(.stop 127 t21718 t25194))))
(.right false 471875000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t21283 t25193)
(.stop 95 t21284 t25193))
(.left false 312500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t21292 t25194)
(.stop 63 t21293 t25194))
(.left true 463012695312500000000000000
(.stop 127 t21294 t25194)
(.stop 95 t21295 t25194))))))
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.left false 437500000000000000000000000
(.stop 159 t21306 t25193)
(.stop 159 t21307 t25193))
(.left false 437500000000000000000000000
(.right false 519062500000000000000000000
(.stop 127 t21306 t25623)
(.stop 159 t21306 t25624))
(.stop 191 t21307 t25194)))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.stop 127 t21296 t25193)
(.stop 191 t21297 t25193))
(.left false 437500000000000000000000000
(.stop 127 t21288 t25193)
(.left true 463012695312500000000000000
(.stop 95 t21300 t25193)
(.stop 95 t21301 t25193))))
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.left true 351333007812500000000000000
(.stop 159 t21308 t25194)
(.stop 159 t21309 t25194))
(.left true 351333007812500000000000000
(.stop 159 t25894 t25194)
(.stop 191 t25895 t25194)))
(.left false 437500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21298 t25194)
(.stop 127 t21299 t25194))
(.left true 463012695312500000000000000
(.stop 159 t21300 t25194)
(.right false 519062500000000000000000000
(.stop 95 t21301 t25623)
(.stop 127 t21301 t25624))))))))
(.left false 375000000000000000000000000
(.left true 309453125000000000000000000
(.left false 312500000000000000000000000
(.right false 660625000000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t25890 t25201)
(.left false 281250000000000000000000000
(.stop 159 t25896 t25201)
(.stop 159 t25897 t25201)))
(.left true 253613281250000000000000000
(.stop 127 t25890 t25202)
(.left false 281250000000000000000000000
(.right false 707812500000000000000000000
(.stop 127 t25896 t25839)
(.stop 159 t25896 t25841))
(.right false 707812500000000000000000000
(.stop 127 t25897 t25839)
(.stop 159 t25897 t25841)))))
(.right false 660625000000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t25892 t25201)
(.right false 613437500000000000000000000
(.stop 159 t25893 t25898)
(.stop 191 t25893 t25899)))
(.left true 253613281250000000000000000
(.stop 127 t25892 t25202)
(.left false 343750000000000000000000000
(.stop 191 t25900 t25202)
(.stop 159 t25901 t25202)))))
(.left false 312500000000000000000000000
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left true 351333007812500000000000000
(.left false 281250000000000000000000000
(.stop 127 t25902 t25201)
(.stop 159 t25903 t25201))
(.left false 281250000000000000000000000
(.stop 127 t25904 t25201)
(.stop 159 t25905 t25201)))
(.left true 351333007812500000000000000
(.left false 281250000000000000000000000
(.right false 707812500000000000000000000
(.stop 127 t25902 t25839)
(.left true 329229736328125000000000000
(.stop 127 t25906 t25841)
(.stop 159 t25907 t25841)))
(.right false 707812500000000000000000000
(.stop 159 t25903 t25839)
(.left true 329229736328125000000000000
(.stop 127 t25908 t25841)
(.stop 159 t25909 t25841))))
(.left false 281250000000000000000000000
(.right false 707812500000000000000000000
(.stop 127 t25904 t25839)
(.left true 375762939453125000000000000
(.right true 247500000000000000000000000
(.stop 95 t25910 t25871)
(.stop 191 t25910 t25872))
(.right true 247500000000000000000000000
(.stop 95 t25911 t25871)
(.left false 265625000000000000000000000
(.stop 127 t25912 t25872)
(.stop 159 t25913 t25872)))))
(.right false 707812500000000000000000000
(.stop 191 t25905 t25839)
(.left true 375762939453125000000000000
(.right true 247500000000000000000000000
(.stop 95 t25914 t25871)
(.stop 359 t25914 t25872))
(.right true 247500000000000000000000000
(.stop 95 t25915 t25871)
(.left false 296875000000000000000000000
(.stop 255 t25916 t25872)
(.stop 319 t25917 t25872))))))))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.left false 281250000000000000000000000
(.stop 95 t25649 t25201)
(.stop 127 t25650 t25201))
(.stop 95 t21293 t25201))
(.left true 463012695312500000000000000
(.left false 281250000000000000000000000
(.right false 707812500000000000000000000
(.stop 127 t25649 t25839)
(.left true 431602783203125000000000000
(.right true 247500000000000000000000000
(.stop 95 t25918 t25871)
(.left false 265625000000000000000000000
(.stop 127 t25919 t25872)
(.stop 159 t25920 t25872)))
(.right true 247500000000000000000000000
(.stop 95 t25921 t25871)
(.stop 127 t25921 t25872))))
(.right false 707812500000000000000000000
(.stop 191 t25650 t25839)
(.left true 431602783203125000000000000
(.right true 247500000000000000000000000
(.stop 95 t25922 t25871)
(.left false 296875000000000000000000000
(.stop 191 t25923 t25872)
(.stop 255 t25924 t25872)))
(.right true 247500000000000000000000000
(.stop 95 t25925 t25871)
(.left false 296875000000000000000000000
(.stop 127 t25926 t25872)
(.stop 159 t25927 t25872))))))
(.left false 281250000000000000000000000
(.right false 707812500000000000000000000
(.stop 95 t25651 t25839)
(.stop 127 t25651 t25841))
(.right false 707812500000000000000000000
(.stop 95 t25652 t25839)
(.left true 496749267578125000000000000
(.stop 127 t25928 t25841)
(.stop 95 t25929 t25841)))))))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left true 351333007812500000000000000
(.right false 613437500000000000000000000
(.stop 127 t21717 t25898)
(.stop 191 t21717 t25899))
(.left false 343750000000000000000000000
(.right false 613437500000000000000000000
(.stop 95 t25930 t25898)
(.stop 127 t25930 t25899))
(.right false 613437500000000000000000000
(.stop 127 t25931 t25898)
(.stop 127 t25931 t25899))))
(.left true 351333007812500000000000000
(.left false 343750000000000000000000000
(.right false 707812500000000000000000000
(.stop 159 t25932 t25839)
(.stop 191 t25932 t25841))
(.right false 707812500000000000000000000
(.stop 159 t25933 t25839)
(.stop 159 t25933 t25841)))
(.left false 343750000000000000000000000
(.right false 707812500000000000000000000
(.stop 319 t25930 t25839)
(.left true 375762939453125000000000000
(.right true 247500000000000000000000000
(.stop 95 t25934 t25871)
(.stop 191 t25934 t25872))
(.right true 247500000000000000000000000
(.stop 95 t25935 t25871)
(.left false 328125000000000000000000000
(.stop 255 t25936 t25872)
(.stop 191 t25937 t25872)))))
(.right false 707812500000000000000000000
(.stop 359 t25931 t25839)
(.left true 375762939453125000000000000
(.stop 191 t25938 t25841)
(.right true 247500000000000000000000000
(.stop 95 t25939 t25871)
(.left false 359375000000000000000000000
(.stop 191 t25940 t25872)
(.stop 159 t25941 t25872))))))))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.left false 343750000000000000000000000
(.stop 255 t25653 t25201)
(.right false 613437500000000000000000000
(.stop 95 t25654 t25898)
(.stop 127 t25654 t25899)))
(.left false 343750000000000000000000000
(.stop 95 t25655 t25201)
(.stop 127 t25658 t25201)))
(.left true 463012695312500000000000000
(.left false 343750000000000000000000000
(.right false 707812500000000000000000000
(.left true 431602783203125000000000000
(.stop 127 t25942 t25839)
(.stop 127 t25943 t25839))
(.left true 431602783203125000000000000
(.right true 247500000000000000000000000
(.stop 95 t25942 t25871)
(.left false 328125000000000000000000000
(.stop 255 t25944 t25872)
(.stop 255 t25945 t25872)))
(.right true 247500000000000000000000000
(.stop 95 t25943 t25871)
(.left false 328125000000000000000000000
(.stop 191 t25946 t25872)
(.stop 191 t25947 t25872)))))
(.right false 707812500000000000000000000
(.left true 431602783203125000000000000
(.stop 127 t25948 t25839)
(.stop 127 t25949 t25839))
(.left true 431602783203125000000000000
(.right true 247500000000000000000000000
(.stop 95 t25948 t25871)
(.left false 359375000000000000000000000
(.stop 255 t25950 t25872)
(.stop 191 t25951 t25872)))
(.right true 247500000000000000000000000
(.stop 95 t25949 t25871)
(.left false 359375000000000000000000000
(.stop 191 t25952 t25872)
(.stop 191 t25953 t25872))))))
(.left false 343750000000000000000000000
(.right false 707812500000000000000000000
(.stop 127 t25655 t25839)
(.left true 496749267578125000000000000
(.stop 191 t25954 t25841)
(.stop 95 t25955 t25841)))
(.right false 707812500000000000000000000
(.stop 127 t25658 t25839)
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.stop 95 t25659 t25871)
(.stop 159 t25659 t25872))
(.stop 127 t25660 t25841)))))))))
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.left false 437500000000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t25956 t25201)
(.stop 191 t25957 t25201))
(.left true 253613281250000000000000000
(.stop 127 t25958 t25201)
(.stop 159 t25959 t25201)))
(.left false 437500000000000000000000000
(.left true 253613281250000000000000000
(.stop 127 t25956 t25202)
(.stop 255 t25957 t25202))
(.stop 255 t21307 t25202)))
(.left true 402519531250000000000000000
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.left true 351333007812500000000000000
(.right false 613437500000000000000000000
(.stop 127 t21308 t25898)
(.stop 159 t21308 t25899))
(.right false 613437500000000000000000000
(.stop 159 t21309 t25898)
(.left false 406250000000000000000000000
(.stop 127 t25960 t25899)
(.stop 159 t25961 t25899))))
(.left true 351333007812500000000000000
(.left false 406250000000000000000000000
(.stop 191 t25962 t25202)
(.stop 159 t25963 t25202))
(.left false 406250000000000000000000000
(.right false 707812500000000000000000000
(.stop 255 t25960 t25839)
(.left true 375762939453125000000000000
(.stop 159 t25964 t25841)
(.stop 255 t25965 t25841)))
(.right false 707812500000000000000000000
(.stop 191 t25961 t25839)
(.stop 255 t25961 t25841)))))
(.right false 660625000000000000000000000
(.left true 351333007812500000000000000
(.stop 159 t25894 t25201)
(.right false 613437500000000000000000000
(.stop 159 t25895 t25898)
(.stop 191 t25895 t25899)))
(.left true 351333007812500000000000000
(.stop 191 t25894 t25202)
(.right false 707812500000000000000000000
(.left false 468750000000000000000000000
(.stop 159 t25966 t25839)
(.stop 159 t25967 t25839))
(.left false 468750000000000000000000000
(.stop 191 t25966 t25841)
(.stop 159 t25967 t25841))))))
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.left false 406250000000000000000000000
(.right false 613437500000000000000000000
(.stop 95 t25663 t25898)
(.stop 127 t25663 t25899))
(.stop 255 t25664 t25201))
(.left false 406250000000000000000000000
(.stop 127 t21312 t25201)
(.right false 613437500000000000000000000
(.stop 95 t21313 t25898)
(.stop 127 t21313 t25899))))
(.left true 463012695312500000000000000
(.left false 406250000000000000000000000
(.right false 707812500000000000000000000
(.stop 191 t25663 t25839)
(.left true 431602783203125000000000000
(.right true 247500000000000000000000000
(.stop 95 t25968 t25871)
(.left false 390625000000000000000000000
(.stop 191 t25969 t25872)
(.stop 159 t25970 t25872)))
(.right true 247500000000000000000000000
(.stop 127 t25971 t25871)
(.stop 319 t25971 t25872))))
(.right false 707812500000000000000000000
(.stop 191 t25664 t25839)
(.left true 431602783203125000000000000
(.stop 255 t25972 t25841)
(.stop 319 t25973 t25841))))
(.left false 406250000000000000000000000
(.right false 707812500000000000000000000
(.stop 159 t21312 t25839)
(.left true 496749267578125000000000000
(.right true 247500000000000000000000000
(.stop 127 t25665 t25871)
(.stop 191 t25665 t25872))
(.stop 159 t25667 t25841)))
(.right false 707812500000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t25670 t25839)
(.stop 127 t25671 t25839))
(.left true 496749267578125000000000000
(.stop 255 t25670 t25841)
(.right true 247500000000000000000000000
(.stop 159 t25671 t25871)
(.stop 159 t25671 t25872)))))))
(.right false 660625000000000000000000000
(.left true 463012695312500000000000000
(.right false 613437500000000000000000000
(.stop 159 t21300 t25898)
(.left false 468750000000000000000000000
(.stop 127 t25674 t25899)
(.stop 127 t25675 t25899)))
(.left false 468750000000000000000000000
(.right false 613437500000000000000000000
(.stop 127 t21316 t25898)
(.stop 159 t21316 t25899))
(.right false 613437500000000000000000000
(.stop 127 t21317 t25898)
(.stop 191 t21317 t25899))))
(.left true 463012695312500000000000000
(.left false 468750000000000000000000000
(.right false 707812500000000000000000000
(.stop 191 t25674 t25839)
(.left true 431602783203125000000000000
(.stop 159 t25974 t25841)
(.stop 191 t25975 t25841)))
(.right false 707812500000000000000000000
(.stop 191 t25675 t25839)
(.stop 319 t25675 t25841)))
(.left false 468750000000000000000000000
(.right false 707812500000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t25676 t25839)
(.stop 159 t25677 t25839))
(.left true 496749267578125000000000000
(.stop 191 t25676 t25841)
(.right true 247500000000000000000000000
(.stop 191 t25677 t25871)
(.stop 159 t25677 t25872))))
(.right false 707812500000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t25678 t25839)
(.stop 159 t25679 t25839))
(.left true 496749267578125000000000000
(.stop 159 t25678 t25841)
(.right true 247500000000000000000000000
(.stop 255 t25679 t25871)
(.stop 191 t25679 t25872))))))))))))
(.left true 905078125000000000000000000
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t21322 t25193)
(.stop 63 t21322 t25194))
(.right false 471875000000000000000000000
(.stop 63 t21323 t25193)
(.left true 611918945312500000000000000
(.stop 95 t21338 t25194)
(.stop 63 t21339 t25194))))
(.left false 312500000000000000000000000
(.stop 47 t21334 t25575)
(.stop 63 t21335 t25575)))
(.left true 700332031250000000000000000
(.left false 312500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t21336 t25201)
(.stop 63 t21337 t25201))
(.left true 611918945312500000000000000
(.left false 281250000000000000000000000
(.stop 95 t25680 t25202)
(.stop 95 t25681 t25202))
(.stop 63 t21337 t25202)))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t21338 t25201)
(.stop 95 t21339 t25201))
(.left true 611918945312500000000000000
(.left false 343750000000000000000000000
(.right false 707812500000000000000000000
(.stop 95 t25976 t25839)
(.stop 95 t25976 t25841))
(.right false 707812500000000000000000000
(.stop 95 t25977 t25839)
(.left true 571202392578125000000000000
(.stop 95 t25684 t25841)
(.stop 95 t25685 t25841))))
(.left false 343750000000000000000000000
(.stop 95 t25686 t25202)
(.stop 95 t25687 t25202)))))
(.left false 312500000000000000000000000
(.right false 660625000000000000000000000
(.stop 47 t21334 t25201)
(.stop 63 t21334 t25202))
(.right false 660625000000000000000000000
(.stop 63 t21335 t25201)
(.stop 95 t21335 t25202)))))
(.right false 566250000000000000000000000
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t21326 t25193)
(.left true 611918945312500000000000000
(.stop 95 t21344 t25193)
(.stop 95 t21345 t25193)))
(.left false 437500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t21342 t25194)
(.stop 95 t21343 t25194))
(.left true 611918945312500000000000000
(.stop 359 t21344 t25194)
(.stop 127 t21345 t25194))))
(.left false 437500000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t21328 t25193)
(.stop 63 t21328 t25194))
(.right false 471875000000000000000000000
(.stop 63 t21329 t25193)
(.stop 127 t21329 t25194))))
(.left true 700332031250000000000000000
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.left false 406250000000000000000000000
(.stop 127 t21348 t25201)
(.stop 255 t21349 t25201))
(.stop 159 t21343 t25201))
(.left true 611918945312500000000000000
(.left false 406250000000000000000000000
(.right false 707812500000000000000000000
(.stop 127 t21348 t25839)
(.left true 571202392578125000000000000
(.stop 159 t25690 t25841)
(.stop 127 t25691 t25841)))
(.right false 707812500000000000000000000
(.left true 571202392578125000000000000
(.stop 127 t25688 t25839)
(.stop 127 t25689 t25839))
(.left true 571202392578125000000000000
(.right true 247500000000000000000000000
(.stop 159 t25688 t25871)
(.stop 127 t25688 t25872))
(.right true 247500000000000000000000000
(.stop 159 t25689 t25871)
(.stop 127 t25689 t25872)))))
(.left false 406250000000000000000000000
(.right false 707812500000000000000000000
(.stop 95 t25978 t25839)
(.stop 95 t25978 t25841))
(.left true 654962158203125000000000000
(.right false 707812500000000000000000000
(.stop 95 t25694 t25839)
(.stop 127 t25694 t25841))
(.stop 95 t25695 t25202)))))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.left false 468750000000000000000000000
(.right false 613437500000000000000000000
(.stop 95 t21350 t25898)
(.stop 127 t21350 t25899))
(.right false 613437500000000000000000000
(.stop 127 t21351 t25898)
(.stop 159 t21351 t25899)))
(.left false 468750000000000000000000000
(.stop 127 t21352 t25201)
(.left true 654962158203125000000000000
(.stop 127 t21353 t25201)
(.stop 95 t21354 t25201))))
(.left true 611918945312500000000000000
(.left false 468750000000000000000000000
(.right false 707812500000000000000000000
(.left true 571202392578125000000000000
(.stop 159 t25696 t25839)
(.stop 159 t25697 t25839))
(.left true 571202392578125000000000000
(.right true 247500000000000000000000000
(.left false 453125000000000000000000000
(.stop 159 t25700 t25871)
(.stop 255 t25701 t25871))
(.stop 159 t25696 t25872))
(.right true 247500000000000000000000000
(.left false 453125000000000000000000000
(.stop 159 t25702 t25871)
(.stop 191 t25703 t25871))
(.stop 127 t25697 t25872))))
(.right false 707812500000000000000000000
(.left true 571202392578125000000000000
(.stop 255 t25698 t25839)
(.stop 191 t25699 t25839))
(.left true 571202392578125000000000000
(.right true 247500000000000000000000000
(.left false 484375000000000000000000000
(.left true 551716613769531250000000000
(.stop 191 t25704 t25871)
(.stop 191 t25705 t25871))
(.left true 551716613769531250000000000
(.stop 191 t25706 t25871)
(.stop 191 t25707 t25871)))
(.stop 159 t25698 t25872))
(.right true 247500000000000000000000000
(.left false 484375000000000000000000000
(.left true 591269836425781250000000000
(.stop 191 t25708 t25871)
(.stop 159 t25709 t25871))
(.left true 591269836425781250000000000
(.stop 191 t25710 t25871)
(.stop 191 t25711 t25871)))
(.stop 159 t25699 t25872)))))
(.left false 468750000000000000000000000
(.left true 654962158203125000000000000
(.right false 707812500000000000000000000
(.stop 95 t25712 t25839)
(.right true 247500000000000000000000000
(.stop 159 t25712 t25871)
(.stop 95 t25712 t25872)))
(.stop 127 t25713 t25202))
(.left true 654962158203125000000000000
(.right false 707812500000000000000000000
(.stop 159 t21353 t25839)
(.right true 247500000000000000000000000
(.left false 484375000000000000000000000
(.stop 159 t25714 t25871)
(.stop 191 t25715 t25871))
(.stop 127 t21353 t25872)))
(.right false 707812500000000000000000000
(.stop 95 t21354 t25839)
(.stop 127 t21354 t25841)))))))
(.left false 437500000000000000000000000
(.right false 660625000000000000000000000
(.stop 127 t21328 t25201)
(.left true 798051757812500000000000000
(.stop 95 t21356 t25202)
(.stop 47 t21357 t25202)))
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t21346 t25201)
(.stop 63 t21347 t25201))
(.left true 798051757812500000000000000
(.left false 468750000000000000000000000
(.stop 95 t25716 t25202)
(.stop 127 t25717 t25202))
(.stop 63 t21347 t25202)))))))
(.left false 375000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 47 t21330 t25575)
(.stop 31 t21331 t25575))
(.left true 1147050781250000000000000000
(.stop 47 t21330 t25217)
(.stop 31 t21331 t25217)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.stop 63 t21332 t25575)
(.stop 31 t21333 t25575))
(.left true 1147050781250000000000000000
(.left false 437500000000000000000000000
(.stop 47 t21358 t25217)
(.stop 47 t21359 t25217))
(.stop 31 t21333 t25217))))))))
(.left true 2915312500000000000000000000
(.left false 250000000000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.stop 31 t21360 t25574)
(.left false 125000000000000000000000000
(.stop 31 t21361 t25576)
(.stop 31 t21363 t25576)))
(.right false 377500000000000000000000000
(.stop 23 t21364 t25574)
(.stop 23 t21364 t25576)))
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left false 375000000000000000000000000
(.stop 31 t21366 t25574)
(.stop 31 t21367 t25574))
(.left false 375000000000000000000000000
(.stop 31 t21366 t25576)
(.stop 31 t21367 t25576)))
(.right false 377500000000000000000000000
(.stop 23 t21368 t25574)
(.stop 23 t21368 t25576))))
(.left false 250000000000000000000000000
(.left true 3883203125000000000000000000
(.stop 23 t21369 t25577)
(.stop 23 t21370 t25577))
(.left true 3883203125000000000000000000
(.stop 23 t21371 t25577)
(.stop 23 t21372 t25577)))))
(.left true 1426250000000000000000000000
(.left false 750000000000000000000000000
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t21373 t25187)
(.stop 95 t21373 t25188))
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.stop 63 t21374 t25187)
(.stop 95 t21377 t25187))
(.left true 402519531250000000000000000
(.stop 95 t21374 t25188)
(.left false 562500000000000000000000000
(.stop 63 t21378 t25188)
(.stop 95 t21379 t25188)))))
(.left true 309453125000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t21380 t25187)
(.stop 95 t21380 t25188))
(.right false 94375000000000000000000000
(.left true 402519531250000000000000000
(.stop 95 t21381 t25187)
(.left false 687500000000000000000000000
(.stop 63 t21382 t25187)
(.stop 95 t21383 t25187)))
(.left true 402519531250000000000000000
(.right false 141562500000000000000000000
(.stop 95 t21381 t25203)
(.stop 95 t21381 t25204))
(.left false 687500000000000000000000000
(.stop 95 t21382 t25188)
(.right false 141562500000000000000000000
(.stop 95 t21383 t25203)
(.stop 95 t21383 t25204)))))))
(.left false 625000000000000000000000000
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.right false 235937500000000000000000000
(.stop 95 t21373 t25189)
(.stop 95 t21373 t25190))
(.left true 402519531250000000000000000
(.right false 235937500000000000000000000
(.stop 95 t21374 t25189)
(.stop 127 t21374 t25190))
(.left false 562500000000000000000000000
(.stop 95 t21378 t25185)
(.right false 235937500000000000000000000
(.stop 95 t21379 t25189)
(.stop 95 t21379 t25190)))))
(.left true 309453125000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t21373 t25191)
(.stop 127 t21373 t25192))
(.left true 402519531250000000000000000
(.left false 562500000000000000000000000
(.stop 127 t21394 t25186)
(.stop 191 t21395 t25186))
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.stop 95 t21396 t25186)
(.stop 95 t21397 t25186))
(.right false 330312500000000000000000000
(.stop 95 t21379 t25191)
(.stop 127 t21379 t25192))))))
(.right false 283125000000000000000000000
(.left true 309453125000000000000000000
(.right false 235937500000000000000000000
(.stop 95 t21380 t25189)
(.stop 95 t21380 t25190))
(.left true 402519531250000000000000000
(.right false 235937500000000000000000000
(.stop 95 t21381 t25189)
(.stop 127 t21381 t25190))
(.left false 687500000000000000000000000
(.right false 235937500000000000000000000
(.stop 95 t21382 t25189)
(.stop 95 t21382 t25190))
(.right false 235937500000000000000000000
(.stop 95 t21383 t25189)
(.stop 127 t21383 t25190)))))
(.left true 309453125000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t21380 t25191)
(.stop 127 t21380 t25192))
(.left true 402519531250000000000000000
(.right false 330312500000000000000000000
(.stop 191 t21381 t25191)
(.left false 687500000000000000000000000
(.stop 127 t21402 t25192)
(.stop 127 t21403 t25192)))
(.left false 687500000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t21382 t25191)
(.stop 159 t21382 t25192))
(.right false 330312500000000000000000000
(.stop 127 t21383 t25191)
(.stop 159 t21383 t25192))))))))
(.left true 905078125000000000000000000
(.left false 625000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.stop 95 t21726 t25187)
(.left false 562500000000000000000000000
(.stop 63 t21408 t25188)
(.stop 95 t21409 t25188)))
(.left false 562500000000000000000000000
(.stop 63 t21410 t25184)
(.stop 95 t21411 t25184)))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t21408 t25185)
(.left true 611918945312500000000000000
(.stop 95 t21412 t25185)
(.stop 95 t21413 t25185)))
(.left false 562500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t21433 t25186)
(.stop 95 t21434 t25186))
(.left true 611918945312500000000000000
(.stop 127 t21412 t25186)
(.stop 95 t21413 t25186))))
(.right false 283125000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t21410 t25185)
(.stop 95 t21411 t25185))
(.left false 562500000000000000000000000
(.stop 63 t21410 t25186)
(.left true 798051757812500000000000000
(.stop 63 t21414 t25186)
(.stop 63 t21415 t25186))))))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t21416 t25187)
(.stop 95 t21417 t25187))
(.left false 687500000000000000000000000
(.stop 95 t21416 t25188)
(.left true 611918945312500000000000000
(.stop 95 t21418 t25188)
(.stop 95 t21419 t25188))))
(.left false 687500000000000000000000000
(.right false 94375000000000000000000000
(.stop 63 t21727 t25187)
(.stop 95 t21727 t25188))
(.right false 94375000000000000000000000
(.stop 95 t25979 t25187)
(.left true 798051757812500000000000000
(.stop 95 t21422 t25188)
(.stop 63 t21423 t25188)))))
(.left true 700332031250000000000000000
(.right false 283125000000000000000000000
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t21424 t25185)
(.stop 95 t21425 t25185))
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.stop 95 t21418 t25189)
(.stop 95 t21418 t25190))
(.right false 235937500000000000000000000
(.stop 95 t21419 t25189)
(.stop 95 t21419 t25190))))
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 95 t21424 t25191)
(.stop 95 t21424 t25192))
(.right false 330312500000000000000000000
(.stop 95 t21425 t25191)
(.stop 95 t21425 t25192)))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t21418 t25191)
(.stop 127 t21418 t25192))
(.right false 330312500000000000000000000
(.stop 95 t21419 t25191)
(.stop 127 t21419 t25192)))))
(.right false 283125000000000000000000000
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t21420 t25185)
(.stop 63 t21421 t25185))
(.left true 798051757812500000000000000
(.stop 127 t21422 t25185)
(.stop 63 t21423 t25185)))
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t21420 t25186)
(.stop 63 t21421 t25186))
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.stop 95 t21422 t25191)
(.stop 95 t21422 t25192))
(.stop 95 t21423 t25186)))))))
(.left false 625000000000000000000000000
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.stop 47 t21426 t25184)
(.left false 562500000000000000000000000
(.stop 47 t21427 t25573)
(.stop 47 t21428 t25573)))
(.stop 47 t21429 t25574))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.left false 687500000000000000000000000
(.stop 47 t21430 t25184)
(.stop 63 t21431 t25184))
(.left false 687500000000000000000000000
(.stop 63 t21430 t25573)
(.right false 283125000000000000000000000
(.stop 63 t21431 t25185)
(.stop 63 t21431 t25186))))
(.right false 188750000000000000000000000
(.stop 47 t21432 t25184)
(.stop 47 t21432 t25573))))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.right false 471875000000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t25980 t25193)
(.stop 191 t25981 t25193))
(.left false 562500000000000000000000000
(.stop 191 t25980 t25194)
(.stop 191 t25981 t25194)))
(.right false 471875000000000000000000000
(.left true 402519531250000000000000000
(.left false 562500000000000000000000000
(.right false 424687500000000000000000000
(.stop 127 t21394 t25209)
(.stop 127 t21394 t25210))
(.right false 424687500000000000000000000
(.stop 127 t21395 t25209)
(.stop 127 t21395 t25210)))
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21396 t25193)
(.stop 127 t21397 t25193))
(.left true 463012695312500000000000000
(.stop 127 t21398 t25193)
(.stop 159 t21399 t25193))))
(.left true 402519531250000000000000000
(.left false 562500000000000000000000000
(.left true 351333007812500000000000000
(.stop 159 t25982 t25194)
(.stop 159 t25983 t25194))
(.left true 351333007812500000000000000
(.stop 159 t25984 t25194)
(.stop 159 t25985 t25194)))
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t21396 t25194)
(.right false 519062500000000000000000000
(.stop 127 t21397 t25623)
(.stop 159 t21397 t25624)))
(.left true 463012695312500000000000000
(.stop 159 t21398 t25194)
(.right false 519062500000000000000000000
(.stop 127 t21399 t25623)
(.stop 191 t21399 t25624)))))))
(.right false 471875000000000000000000000
(.left true 309453125000000000000000000
(.right false 424687500000000000000000000
(.stop 159 t21380 t25209)
(.stop 191 t21380 t25210))
(.left true 402519531250000000000000000
(.left false 687500000000000000000000000
(.right false 424687500000000000000000000
(.stop 127 t21402 t25209)
(.stop 127 t21402 t25210))
(.right false 424687500000000000000000000
(.stop 127 t21403 t25209)
(.stop 127 t21403 t25210)))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21390 t25193)
(.right false 424687500000000000000000000
(.stop 127 t21391 t25209)
(.stop 127 t21391 t25210)))
(.left true 463012695312500000000000000
(.stop 159 t21384 t25193)
(.stop 191 t21385 t25193)))))
(.left true 309453125000000000000000000
(.left false 687500000000000000000000000
(.stop 191 t25986 t25194)
(.stop 191 t25987 t25194))
(.left true 402519531250000000000000000
(.left false 687500000000000000000000000
(.right false 519062500000000000000000000
(.stop 159 t21402 t25623)
(.stop 159 t21402 t25624))
(.stop 255 t21403 t25194))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t21390 t25194)
(.right false 519062500000000000000000000
(.stop 127 t21391 t25623)
(.stop 159 t21391 t25624)))
(.left true 463012695312500000000000000
(.stop 159 t21384 t25194)
(.stop 191 t21385 t25194)))))))
(.left false 625000000000000000000000000
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.left false 562500000000000000000000000
(.stop 191 t25980 t25201)
(.stop 159 t25981 t25201))
(.left false 562500000000000000000000000
(.stop 191 t25980 t25202)
(.stop 159 t25981 t25202)))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left false 562500000000000000000000000
(.left true 351333007812500000000000000
(.stop 159 t25982 t25201)
(.stop 191 t25983 t25201))
(.left true 351333007812500000000000000
(.stop 159 t25984 t25201)
(.stop 159 t25985 t25201)))
(.left false 562500000000000000000000000
(.left true 351333007812500000000000000
(.stop 159 t25982 t25202)
(.stop 255 t25983 t25202))
(.left true 351333007812500000000000000
(.stop 127 t25984 t25202)
(.stop 159 t25985 t25202))))
(.right false 660625000000000000000000000
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.right false 613437500000000000000000000
(.stop 159 t21396 t25898)
(.stop 191 t21396 t25899))
(.right false 613437500000000000000000000
(.left false 531250000000000000000000000
(.stop 127 t21404 t25898)
(.stop 159 t21405 t25898))
(.left false 531250000000000000000000000
(.stop 191 t21404 t25899)
(.stop 255 t21405 t25899))))
(.left true 463012695312500000000000000
(.stop 255 t21398 t25201)
(.right false 613437500000000000000000000
(.left false 593750000000000000000000000
(.stop 159 t21406 t25898)
(.stop 159 t21407 t25898))
(.left false 593750000000000000000000000
(.stop 191 t21406 t25899)
(.stop 191 t21407 t25899)))))
(.left false 562500000000000000000000000
(.left true 463012695312500000000000000
(.right false 707812500000000000000000000
(.left false 531250000000000000000000000
(.stop 159 t25722 t25839)
(.stop 159 t25723 t25839))
(.left false 531250000000000000000000000
(.stop 191 t25722 t25841)
(.stop 159 t25723 t25841)))
(.left false 531250000000000000000000000
(.right false 707812500000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t25724 t25839)
(.stop 191 t25725 t25839))
(.left true 496749267578125000000000000
(.stop 159 t25724 t25841)
(.right true 247500000000000000000000000
(.stop 255 t25725 t25871)
(.stop 191 t25725 t25872))))
(.right false 707812500000000000000000000
(.left true 496749267578125000000000000
(.stop 127 t25726 t25839)
(.stop 191 t25727 t25839))
(.left true 496749267578125000000000000
(.stop 159 t25726 t25841)
(.stop 255 t25727 t25841)))))
(.left true 463012695312500000000000000
(.stop 319 t21398 t25202)
(.left false 593750000000000000000000000
(.right false 707812500000000000000000000
(.stop 319 t21406 t25839)
(.left true 496749267578125000000000000
(.stop 127 t25730 t25841)
(.stop 191 t25731 t25841)))
(.right false 707812500000000000000000000
(.stop 255 t21407 t25839)
(.stop 255 t21407 t25841))))))))
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t25986 t25201)
(.stop 159 t25987 t25201))
(.stop 191 t21380 t25202))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.stop 255 t21402 t25201)
(.stop 159 t21403 t25201))
(.left false 687500000000000000000000000
(.stop 191 t21402 t25202)
(.stop 159 t21403 t25202)))
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t21390 t25201)
(.right false 613437500000000000000000000
(.stop 191 t21391 t25898)
(.stop 255 t21391 t25899)))
(.left true 463012695312500000000000000
(.stop 159 t21384 t25201)
(.stop 255 t21385 t25201)))
(.left false 687500000000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t21390 t25202)
(.right false 707812500000000000000000000
(.stop 319 t21391 t25839)
(.left true 496749267578125000000000000
(.stop 127 t25734 t25841)
(.stop 191 t25735 t25841))))
(.left true 463012695312500000000000000
(.stop 159 t21384 t25202)
(.stop 255 t21385 t25202))))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 625000000000000000000000000
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 562500000000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t21433 t25193)
(.stop 95 t21434 t25193))
(.left true 611918945312500000000000000
(.right false 424687500000000000000000000
(.stop 95 t21412 t25209)
(.stop 127 t21412 t25210))
(.right false 424687500000000000000000000
(.stop 95 t21413 t25209)
(.stop 127 t21413 t25210))))
(.left false 562500000000000000000000000
(.left true 611918945312500000000000000
(.right false 519062500000000000000000000
(.stop 127 t21433 t25623)
(.stop 191 t21433 t25624))
(.left false 531250000000000000000000000
(.stop 95 t21437 t25194)
(.stop 159 t21438 t25194)))
(.left true 611918945312500000000000000
(.right false 519062500000000000000000000
(.stop 159 t21412 t25623)
(.left false 593750000000000000000000000
(.stop 127 t21445 t25624)
(.stop 159 t21446 t25624)))
(.right false 519062500000000000000000000
(.stop 159 t21413 t25623)
(.left false 593750000000000000000000000
(.stop 127 t21447 t25624)
(.stop 127 t21448 t25624))))))
(.left false 562500000000000000000000000
(.right false 471875000000000000000000000
(.left true 798051757812500000000000000
(.stop 63 t21435 t25193)
(.stop 47 t21436 t25193))
(.left true 798051757812500000000000000
(.stop 95 t21435 t25194)
(.stop 63 t21436 t25194)))
(.right false 471875000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t21414 t25193)
(.stop 63 t21415 t25193))
(.left true 798051757812500000000000000
(.stop 159 t21414 t25194)
(.stop 63 t21415 t25194)))))
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.right false 424687500000000000000000000
(.stop 127 t21424 t25209)
(.stop 127 t21424 t25210))
(.right false 424687500000000000000000000
(.stop 127 t21425 t25209)
(.stop 127 t21425 t25210)))
(.left true 611918945312500000000000000
(.right false 424687500000000000000000000
(.stop 127 t21418 t25209)
(.stop 159 t21418 t25210))
(.right false 424687500000000000000000000
(.stop 127 t21419 t25209)
(.stop 159 t21419 t25210))))
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.right false 519062500000000000000000000
(.stop 255 t21424 t25623)
(.left false 656250000000000000000000000
(.stop 159 t21467 t25624)
(.stop 191 t21468 t25624)))
(.right false 519062500000000000000000000
(.stop 191 t21425 t25623)
(.left false 656250000000000000000000000
(.stop 159 t21465 t25624)
(.stop 159 t21466 t25624))))
(.left true 611918945312500000000000000
(.right false 519062500000000000000000000
(.stop 255 t21418 t25623)
(.left true 571202392578125000000000000
(.stop 127 t21471 t25624)
(.stop 159 t21472 t25624)))
(.right false 519062500000000000000000000
(.stop 255 t21419 t25623)
(.left false 718750000000000000000000000
(.stop 127 t25795 t25624)
(.stop 159 t25796 t25624))))))
(.right false 471875000000000000000000000
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.stop 159 t21420 t25193)
(.stop 63 t21421 t25193))
(.left true 798051757812500000000000000
(.right false 424687500000000000000000000
(.stop 127 t21422 t25209)
(.stop 127 t21422 t25210))
(.stop 95 t21423 t25193)))
(.left false 687500000000000000000000000
(.left true 798051757812500000000000000
(.left false 656250000000000000000000000
(.stop 127 t21475 t25194)
(.stop 159 t21476 t25194))
(.stop 95 t21421 t25194))
(.left true 798051757812500000000000000
(.left false 718750000000000000000000000
(.stop 191 t21460 t25194)
(.stop 255 t21461 t25194))
(.stop 95 t21423 t25194))))))
(.left false 625000000000000000000000000
(.left true 700332031250000000000000000
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.left false 531250000000000000000000000
(.right false 613437500000000000000000000
(.stop 127 t21439 t25898)
(.stop 359 t21439 t25899))
(.right false 613437500000000000000000000
(.stop 159 t21440 t25898)
(.left true 571202392578125000000000000
(.stop 159 t21734 t25899)
(.stop 159 t21735 t25899))))
(.left false 531250000000000000000000000
(.left true 654962158203125000000000000
(.stop 319 t21441 t25201)
(.stop 127 t21442 t25201))
(.left true 654962158203125000000000000
(.right false 613437500000000000000000000
(.stop 127 t21443 t25898)
(.stop 159 t21443 t25899))
(.stop 159 t21444 t25201))))
(.left true 611918945312500000000000000
(.left false 531250000000000000000000000
(.right false 707812500000000000000000000
(.left true 571202392578125000000000000
(.stop 319 t25738 t25839)
(.stop 255 t25739 t25839))
(.left true 571202392578125000000000000
(.right true 247500000000000000000000000
(.left false 515625000000000000000000000
(.left true 551716613769531250000000000
(.stop 191 t25740 t25871)
(.stop 255 t25741 t25871))
(.left true 551716613769531250000000000
(.stop 191 t25742 t25871)
(.stop 255 t25743 t25871)))
(.stop 191 t25738 t25872))
(.right true 247500000000000000000000000
(.left false 515625000000000000000000000
(.left true 591269836425781250000000000
(.stop 255 t25744 t25871)
(.stop 255 t25745 t25871))
(.left true 591269836425781250000000000
(.stop 255 t25746 t25871)
(.stop 255 t25747 t25871)))
(.stop 159 t25739 t25872))))
(.left true 571202392578125000000000000
(.right false 707812500000000000000000000
(.right true 247500000000000000000000000
(.stop 191 t21734 t25988)
(.stop 159 t21734 t25989))
(.right true 247500000000000000000000000
(.left true 551716613769531250000000000
(.stop 255 t25748 t25871)
(.stop 359 t25990 t25871))
(.stop 191 t21734 t25872)))
(.right false 707812500000000000000000000
(.right true 247500000000000000000000000
(.stop 191 t21735 t25988)
(.stop 127 t21735 t25989))
(.right true 247500000000000000000000000
(.left true 591269836425781250000000000
(.left false 546875000000000000000000000
(.stop 255 t25751 t25871)
(.stop 255 t25754 t25871))
(.left false 546875000000000000000000000
(.stop 255 t25755 t25871)
(.stop 255 t25756 t25871)))
(.stop 191 t21735 t25872)))))
(.left false 531250000000000000000000000
(.left true 654962158203125000000000000
(.right false 707812500000000000000000000
(.stop 191 t21441 t25839)
(.right true 247500000000000000000000000
(.left false 515625000000000000000000000
(.stop 319 t25991 t25871)
(.left true 633149719238281250000000000
(.stop 191 t25759 t25871)
(.stop 159 t25760 t25871)))
(.stop 127 t21441 t25872)))
(.right false 707812500000000000000000000
(.stop 127 t21442 t25839)
(.stop 191 t21442 t25841)))
(.left true 654962158203125000000000000
(.right false 707812500000000000000000000
(.stop 319 t21443 t25839)
(.right true 247500000000000000000000000
(.left true 633149719238281250000000000
(.left false 546875000000000000000000000
(.stop 191 t25761 t25871)
(.stop 255 t25762 t25871))
(.stop 255 t25763 t25871))
(.stop 159 t21443 t25872)))
(.right false 707812500000000000000000000
(.stop 159 t21444 t25839)
(.right true 247500000000000000000000000
(.stop 191 t21444 t25871)
(.stop 95 t21444 t25872)))))))
(.right false 660625000000000000000000000
(.left true 611918945312500000000000000
(.right false 613437500000000000000000000
(.left false 593750000000000000000000000
(.stop 191 t21445 t25898)
(.stop 255 t21446 t25898))
(.left false 593750000000000000000000000
(.left true 571202392578125000000000000
(.stop 191 t21449 t25899)
(.stop 159 t21450 t25899))
(.left true 571202392578125000000000000
(.stop 159 t21451 t25899)
(.stop 191 t21452 t25899))))
(.left false 593750000000000000000000000
(.left true 654962158203125000000000000
(.right false 613437500000000000000000000
(.stop 127 t21736 t25898)
(.stop 159 t21736 t25899))
(.stop 191 t21737 t25201))
(.left true 654962158203125000000000000
(.right false 613437500000000000000000000
(.stop 127 t21738 t25898)
(.stop 159 t21738 t25899))
(.stop 359 t21739 t25201))))
(.left true 611918945312500000000000000
(.left false 593750000000000000000000000
(.left true 571202392578125000000000000
(.right false 707812500000000000000000000
(.stop 319 t21449 t25839)
(.right true 247500000000000000000000000
(.stop 319 t21449 t25871)
(.stop 191 t21449 t25872)))
(.right false 707812500000000000000000000
(.right true 247500000000000000000000000
(.stop 191 t21450 t25988)
(.stop 127 t21450 t25989))
(.right true 247500000000000000000000000
(.left true 591269836425781250000000000
(.stop 319 t25992 t25871)
(.left false 578125000000000000000000000
(.stop 255 t25768 t25871)
(.stop 255 t25769 t25871)))
(.stop 159 t21450 t25872))))
(.left true 571202392578125000000000000
(.right false 707812500000000000000000000
(.stop 255 t21451 t25839)
(.stop 319 t21451 t25841))
(.right false 707812500000000000000000000
(.right true 247500000000000000000000000
(.stop 191 t21452 t25988)
(.stop 127 t21452 t25989))
(.right true 247500000000000000000000000
(.left true 591269836425781250000000000
(.stop 255 t25770 t25871)
(.stop 255 t25993 t25871))
(.stop 159 t21452 t25872)))))
(.left false 593750000000000000000000000
(.left true 654962158203125000000000000
(.right false 707812500000000000000000000
(.right true 247500000000000000000000000
(.stop 191 t21736 t25988)
(.stop 127 t21736 t25989))
(.right true 247500000000000000000000000
(.left true 633149719238281250000000000
(.left false 578125000000000000000000000
(.stop 255 t25774 t25871)
(.stop 191 t25775 t25871))
(.stop 255 t25994 t25871))
(.stop 159 t21736 t25872)))
(.right false 707812500000000000000000000
(.stop 159 t21737 t25839)
(.right true 247500000000000000000000000
(.stop 191 t21737 t25871)
(.stop 127 t21737 t25872))))
(.left true 654962158203125000000000000
(.right false 707812500000000000000000000
(.stop 319 t21738 t25839)
(.right true 247500000000000000000000000
(.left true 633149719238281250000000000
(.stop 255 t25778 t25871)
(.stop 255 t25779 t25871))
(.stop 159 t21738 t25872)))
(.right false 707812500000000000000000000
(.stop 191 t21739 t25839)
(.right true 247500000000000000000000000
(.stop 255 t21739 t25871)
(.stop 127 t21739 t25872))))))))
(.left false 562500000000000000000000000
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.left false 531250000000000000000000000
(.stop 95 t25780 t25201)
(.stop 95 t25781 t25201))
(.stop 63 t21436 t25201))
(.left true 798051757812500000000000000
(.left false 531250000000000000000000000
(.left true 748028564453125000000000000
(.stop 127 t25782 t25202)
(.stop 95 t25783 t25202))
(.left true 748028564453125000000000000
(.stop 159 t25784 t25202)
(.stop 95 t25785 t25202)))
(.stop 63 t21436 t25202)))
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.left false 593750000000000000000000000
(.stop 159 t21453 t25201)
(.stop 319 t21454 t25201))
(.stop 95 t21415 t25201))
(.left true 798051757812500000000000000
(.left false 593750000000000000000000000
(.left true 748028564453125000000000000
(.stop 255 t25788 t25202)
(.stop 95 t25789 t25202))
(.left true 748028564453125000000000000
(.right false 707812500000000000000000000
(.stop 127 t25786 t25839)
(.stop 159 t25786 t25841))
(.stop 95 t25787 t25202)))
(.stop 95 t21415 t25202)))))
(.left true 700332031250000000000000000
(.right false 660625000000000000000000000
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.right false 613437500000000000000000000
(.left false 656250000000000000000000000
(.stop 255 t21467 t25898)
(.stop 255 t21468 t25898))
(.left true 571202392578125000000000000
(.stop 255 t21463 t25899)
(.left false 656250000000000000000000000
(.stop 191 t21742 t25899)
(.stop 191 t21743 t25899))))
(.left false 656250000000000000000000000
(.left true 654962158203125000000000000
(.right false 613437500000000000000000000
(.stop 127 t21744 t25898)
(.stop 159 t21744 t25899))
(.right false 613437500000000000000000000
(.stop 127 t21746 t25898)
(.stop 159 t21746 t25899)))
(.left true 654962158203125000000000000
(.right false 613437500000000000000000000
(.stop 159 t21745 t25898)
(.stop 159 t21745 t25899))
(.right false 613437500000000000000000000
(.stop 127 t21747 t25898)
(.stop 159 t21747 t25899)))))
(.left true 611918945312500000000000000
(.right false 613437500000000000000000000
(.left true 571202392578125000000000000
(.stop 159 t21471 t25898)
(.stop 191 t21472 t25898))
(.left true 571202392578125000000000000
(.stop 159 t21471 t25899)
(.stop 255 t21472 t25899)))
(.left true 654962158203125000000000000
(.right false 613437500000000000000000000
(.stop 255 t21473 t25898)
(.left false 718750000000000000000000000
(.stop 159 t25803 t25899)
(.stop 159 t25804 t25899)))
(.left false 718750000000000000000000000
(.stop 255 t25805 t25201)
(.stop 191 t25806 t25201)))))
(.left false 687500000000000000000000000
(.left true 611918945312500000000000000
(.left true 571202392578125000000000000
(.right false 707812500000000000000000000
(.left false 656250000000000000000000000
(.stop 191 t25797 t25839)
(.stop 159 t25798 t25839))
(.left false 656250000000000000000000000
(.stop 255 t25797 t25841)
(.stop 159 t25798 t25841)))
(.left false 656250000000000000000000000
(.right false 707812500000000000000000000
(.stop 255 t21742 t25839)
(.right true 247500000000000000000000000
(.stop 255 t21742 t25871)
(.stop 159 t21742 t25872)))
(.right false 707812500000000000000000000
(.stop 191 t21743 t25839)
(.stop 255 t21743 t25841))))
(.left true 654962158203125000000000000
(.left false 656250000000000000000000000
(.right false 707812500000000000000000000
(.stop 255 t21744 t25839)
(.right true 247500000000000000000000000
(.stop 255 t21744 t25871)
(.stop 127 t21744 t25872)))
(.right false 707812500000000000000000000
(.stop 191 t21745 t25839)
(.stop 319 t21745 t25841)))
(.left false 656250000000000000000000000
(.right false 707812500000000000000000000
(.stop 191 t21746 t25839)
(.right true 247500000000000000000000000
(.stop 255 t21746 t25871)
(.stop 127 t21746 t25872)))
(.right false 707812500000000000000000000
(.stop 191 t21747 t25839)
(.stop 255 t21747 t25841)))))
(.left true 611918945312500000000000000
(.left true 571202392578125000000000000
(.stop 319 t21471 t25202)
(.right false 707812500000000000000000000
(.stop 319 t21472 t25839)
(.left false 718750000000000000000000000
(.stop 191 t25799 t25841)
(.stop 159 t25800 t25841))))
(.left true 654962158203125000000000000
(.left false 718750000000000000000000000
(.right false 707812500000000000000000000
(.stop 191 t25803 t25839)
(.stop 255 t25803 t25841))
(.stop 255 t25804 t25202))
(.left false 718750000000000000000000000
(.right false 707812500000000000000000000
(.stop 191 t25805 t25839)
(.stop 191 t25805 t25841))
(.stop 255 t25806 t25202))))))
(.left false 687500000000000000000000000
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.left false 656250000000000000000000000
(.left true 748028564453125000000000000
(.stop 159 t25809 t25201)
(.stop 95 t25810 t25201))
(.left true 748028564453125000000000000
(.stop 159 t25811 t25201)
(.stop 95 t25812 t25201)))
(.stop 95 t21421 t25201))
(.left true 798051757812500000000000000
(.left false 656250000000000000000000000
(.left true 748028564453125000000000000
(.right false 707812500000000000000000000
(.stop 127 t25809 t25839)
(.stop 159 t25809 t25841))
(.stop 127 t25810 t25202))
(.left true 748028564453125000000000000
(.right false 707812500000000000000000000
(.stop 159 t25811 t25839)
(.stop 159 t25811 t25841))
(.stop 127 t25812 t25202)))
(.stop 127 t21421 t25202)))
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.left true 748028564453125000000000000
(.left false 718750000000000000000000000
(.stop 159 t25813 t25201)
(.stop 159 t25814 t25201))
(.stop 159 t21478 t25201))
(.stop 127 t21423 t25201))
(.left true 798051757812500000000000000
(.left true 748028564453125000000000000
(.left false 718750000000000000000000000
(.stop 319 t25813 t25202)
(.stop 255 t25814 t25202))
(.stop 319 t21478 t25202))
(.stop 159 t21423 t25202)))))))
(.left false 625000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 562500000000000000000000000
(.stop 47 t21427 t25575)
(.stop 63 t21428 t25575))
(.stop 47 t21429 t25575))
(.left true 1147050781250000000000000000
(.left false 562500000000000000000000000
(.stop 63 t21427 t25217)
(.stop 159 t21428 t25217))
(.stop 47 t21429 t25217)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 687500000000000000000000000
(.right false 471875000000000000000000000
(.stop 63 t21430 t25193)
(.stop 63 t21430 t25194))
(.right false 471875000000000000000000000
(.stop 63 t21431 t25193)
(.stop 95 t21431 t25194)))
(.stop 47 t21432 t25575))
(.left true 1147050781250000000000000000
(.left false 687500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t21481 t25217)
(.stop 47 t21482 t25217))
(.left true 1021411132812500000000000000
(.stop 95 t21483 t25217)
(.stop 47 t21484 t25217)))
(.stop 47 t21432 t25217)))))))
(.right false 377500000000000000000000000
(.left true 532812500000000000000000000
(.right false 188750000000000000000000000
(.left false 875000000000000000000000000
(.right false 94375000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t21485 t25187)
(.left true 402519531250000000000000000
(.stop 95 t21486 t25187)
(.left false 812500000000000000000000000
(.stop 95 t21487 t25187)
(.left true 463012695312500000000000000
(.stop 95 t21766 t25187)
(.stop 95 t21767 t25187)))))
(.left true 309453125000000000000000000
(.stop 95 t21485 t25188)
(.left true 402519531250000000000000000
(.right false 141562500000000000000000000
(.stop 95 t21486 t25203)
(.stop 95 t21486 t25204))
(.left false 812500000000000000000000000
(.right false 141562500000000000000000000
(.stop 95 t21487 t25203)
(.stop 95 t21487 t25204))
(.right false 141562500000000000000000000
(.stop 95 t21488 t25203)
(.stop 95 t21488 t25204))))))
(.right false 94375000000000000000000000
(.left true 309453125000000000000000000
(.stop 95 t21491 t25187)
(.left true 402519531250000000000000000
(.stop 95 t21492 t25187)
(.left false 937500000000000000000000000
(.right false 47187500000000000000000000
(.stop 95 t21493 t25583)
(.stop 95 t21493 t25585))
(.right false 47187500000000000000000000
(.stop 95 t21494 t25583)
(.stop 95 t21494 t25585)))))
(.left true 309453125000000000000000000
(.stop 95 t21491 t25188)
(.left true 402519531250000000000000000
(.right false 141562500000000000000000000
(.stop 95 t21492 t25203)
(.stop 95 t21492 t25204))
(.left false 937500000000000000000000000
(.right false 141562500000000000000000000
(.stop 95 t21493 t25203)
(.stop 127 t21493 t25204))
(.right false 141562500000000000000000000
(.stop 95 t21494 t25203)
(.stop 127 t21494 t25204)))))))
(.right false 283125000000000000000000000
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right false 235937500000000000000000000
(.stop 95 t21485 t25189)
(.stop 95 t21485 t25190))
(.left true 402519531250000000000000000
(.right false 235937500000000000000000000
(.stop 127 t21486 t25189)
(.stop 159 t21486 t25190))
(.right false 235937500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t21487 t25189)
(.stop 127 t21488 t25189))
(.left false 812500000000000000000000000
(.stop 127 t21487 t25190)
(.stop 127 t21488 t25190)))))
(.left true 309453125000000000000000000
(.right false 235937500000000000000000000
(.stop 95 t21491 t25189)
(.stop 95 t21491 t25190))
(.left true 402519531250000000000000000
(.right false 235937500000000000000000000
(.stop 127 t21492 t25189)
(.stop 191 t21492 t25190))
(.right false 235937500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t21493 t25189)
(.stop 127 t21494 t25189))
(.left false 937500000000000000000000000
(.stop 127 t21493 t25190)
(.stop 127 t21494 t25190))))))
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t21485 t25191)
(.stop 159 t21485 t25192))
(.left true 402519531250000000000000000
(.right false 330312500000000000000000000
(.stop 255 t21486 t25191)
(.left false 812500000000000000000000000
(.stop 127 t25995 t25192)
(.stop 127 t25996 t25192)))
(.left false 812500000000000000000000000
(.right false 330312500000000000000000000
(.stop 159 t21487 t25191)
(.stop 159 t21487 t25192))
(.right false 330312500000000000000000000
(.stop 159 t21488 t25191)
(.stop 159 t21488 t25192)))))
(.left true 309453125000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t21491 t25191)
(.stop 127 t21491 t25192))
(.left true 402519531250000000000000000
(.right false 330312500000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t25997 t25191)
(.stop 127 t25998 t25191))
(.left false 937500000000000000000000000
(.stop 127 t25997 t25192)
(.stop 127 t25998 t25192)))
(.left false 937500000000000000000000000
(.right false 330312500000000000000000000
(.stop 127 t21493 t25191)
(.stop 127 t21493 t25192))
(.right false 330312500000000000000000000
(.stop 127 t21494 t25191)
(.stop 127 t21494 t25192))))))))
(.left true 905078125000000000000000000
(.left false 875000000000000000000000000
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.stop 95 t21501 t25187)
(.stop 95 t21502 t25187))
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.stop 95 t21503 t25583)
(.stop 95 t21503 t25585))
(.right false 47187500000000000000000000
(.stop 95 t21508 t25583)
(.stop 95 t21508 t25585))))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.stop 95 t21501 t25203)
(.stop 95 t21501 t25204))
(.right false 141562500000000000000000000
(.stop 95 t21502 t25203)
(.stop 95 t21502 t25204)))
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.stop 95 t21503 t25203)
(.stop 127 t21503 t25204))
(.right false 141562500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t21504 t25203)
(.stop 95 t21505 t25203))
(.left false 843750000000000000000000000
(.stop 95 t21504 t25204)
(.stop 95 t21505 t25204))))))
(.left false 812500000000000000000000000
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.stop 95 t21510 t25187)
(.stop 63 t21511 t25187))
(.left true 798051757812500000000000000
(.right false 141562500000000000000000000
(.stop 95 t21510 t25203)
(.stop 95 t21510 t25204))
(.stop 63 t21511 t25188)))
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.left false 843750000000000000000000000
(.stop 95 t21512 t25187)
(.stop 95 t21513 t25187))
(.stop 95 t21514 t25187))
(.left true 798051757812500000000000000
(.right false 141562500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t21512 t25203)
(.stop 95 t21513 t25203))
(.left false 843750000000000000000000000
(.stop 95 t21512 t25204)
(.stop 95 t21513 t25204)))
(.stop 191 t21514 t25188)))))
(.right false 283125000000000000000000000
(.left true 700332031250000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 235937500000000000000000000
(.stop 95 t21501 t25189)
(.stop 127 t21501 t25190))
(.right false 235937500000000000000000000
(.stop 95 t21502 t25189)
(.stop 127 t21502 t25190)))
(.right false 235937500000000000000000000
(.left true 611918945312500000000000000
(.stop 127 t21503 t25189)
(.left false 843750000000000000000000000
(.stop 95 t21504 t25189)
(.stop 127 t21505 t25189)))
(.left true 611918945312500000000000000
(.stop 127 t21503 t25190)
(.left false 843750000000000000000000000
(.stop 95 t21504 t25190)
(.stop 127 t21505 t25190)))))
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.right false 235937500000000000000000000
(.stop 95 t21510 t25189)
(.stop 95 t21510 t25190))
(.stop 95 t21511 t25185))
(.left true 798051757812500000000000000
(.right false 235937500000000000000000000
(.left false 843750000000000000000000000
(.stop 95 t21512 t25189)
(.stop 95 t21513 t25189))
(.left false 843750000000000000000000000
(.stop 95 t21512 t25190)
(.stop 127 t21513 t25190)))
(.right false 235937500000000000000000000
(.stop 95 t21514 t25189)
(.stop 95 t21514 t25190)))))
(.left true 700332031250000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t21501 t25191)
(.stop 127 t21501 t25192))
(.right false 330312500000000000000000000
(.stop 127 t21502 t25191)
(.stop 127 t21502 t25192)))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t21503 t25191)
(.stop 127 t21503 t25192))
(.right false 330312500000000000000000000
(.stop 159 t21508 t25191)
(.stop 159 t21508 t25192))))
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.stop 127 t21510 t25191)
(.stop 127 t21510 t25192))
(.stop 95 t21511 t25186))
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.stop 191 t21519 t25191)
(.stop 159 t21519 t25192))
(.right false 330312500000000000000000000
(.stop 95 t21514 t25191)
(.stop 95 t21514 t25192)))))))
(.right false 188750000000000000000000000
(.left true 700332031250000000000000000
(.right false 94375000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.stop 95 t21520 t25583)
(.stop 127 t21520 t25585))
(.right false 47187500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t21523 t25583)
(.stop 95 t21524 t25583))
(.left false 906250000000000000000000000
(.stop 95 t21523 t25585)
(.left true 654962158203125000000000000
(.stop 95 t21525 t25585)
(.stop 95 t21526 t25585)))))
(.left true 611918945312500000000000000
(.right false 47187500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t21538 t25583)
(.stop 95 t21539 t25583))
(.left false 968750000000000000000000000
(.stop 95 t21538 t25585)
(.stop 95 t21539 t25585)))
(.right false 47187500000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t21528 t25583)
(.stop 95 t21529 t25583))
(.left true 654962158203125000000000000
(.stop 95 t21532 t25583)
(.right true 247500000000000000000000000
(.stop 95 t21540 t25599)
(.stop 95 t21540 t25600))))
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t21528 t25585)
(.stop 127 t21529 t25585))
(.left true 654962158203125000000000000
(.stop 95 t21532 t25585)
(.right true 247500000000000000000000000
(.stop 95 t21540 t25601)
(.stop 95 t21540 t25602)))))))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t25822 t25203)
(.stop 95 t25823 t25203))
(.left false 906250000000000000000000000
(.stop 95 t25822 t25204)
(.stop 95 t25823 t25204)))
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t21523 t25203)
(.left true 654962158203125000000000000
(.stop 95 t21525 t25203)
(.stop 95 t21526 t25203)))
(.left false 906250000000000000000000000
(.stop 127 t21523 t25204)
(.left true 654962158203125000000000000
(.stop 95 t21525 t25204)
(.stop 95 t21526 t25204)))))
(.left true 611918945312500000000000000
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t21538 t25203)
(.stop 95 t21539 t25203))
(.left false 968750000000000000000000000
(.stop 127 t21538 t25204)
(.stop 127 t21539 t25204)))
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 95 t21528 t25203)
(.right true 247500000000000000000000000
(.stop 95 t21529 t25617)
(.stop 95 t21529 t25618)))
(.left true 654962158203125000000000000
(.stop 127 t21532 t25203)
(.right true 247500000000000000000000000
(.stop 127 t21540 t25617)
(.stop 95 t21540 t25618))))
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 127 t21528 t25204)
(.stop 127 t21529 t25204))
(.left true 654962158203125000000000000
(.stop 127 t21532 t25204)
(.right true 247500000000000000000000000
(.stop 127 t21540 t25621)
(.stop 95 t21540 t25622))))))))
(.left false 937500000000000000000000000
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.left false 906250000000000000000000000
(.right false 47187500000000000000000000
(.stop 95 t21554 t25583)
(.stop 95 t21554 t25585))
(.right false 47187500000000000000000000
(.stop 127 t21555 t25583)
(.left true 748028564453125000000000000
(.stop 95 t21549 t25585)
(.stop 95 t21550 t25585))))
(.left false 906250000000000000000000000
(.stop 95 t21551 t25187)
(.right false 47187500000000000000000000
(.stop 95 t21601 t25583)
(.stop 95 t21601 t25585))))
(.left true 798051757812500000000000000
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t21554 t25203)
(.left true 748028564453125000000000000
(.stop 95 t21549 t25203)
(.stop 95 t21550 t25203)))
(.left false 906250000000000000000000000
(.stop 127 t21554 t25204)
(.left true 748028564453125000000000000
(.stop 95 t21549 t25204)
(.stop 95 t21550 t25204))))
(.right false 141562500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t21551 t25203)
(.stop 95 t21601 t25203))
(.left false 906250000000000000000000000
(.stop 95 t21551 t25204)
(.stop 95 t21601 t25204)))))
(.right false 94375000000000000000000000
(.left true 798051757812500000000000000
(.left false 968750000000000000000000000
(.right false 47187500000000000000000000
(.left true 748028564453125000000000000
(.stop 95 t21556 t25583)
(.stop 95 t21557 t25583))
(.left true 748028564453125000000000000
(.stop 127 t21556 t25585)
(.stop 95 t21557 t25585)))
(.right false 47187500000000000000000000
(.left true 748028564453125000000000000
(.right true 247500000000000000000000000
(.stop 95 t21583 t25599)
(.stop 95 t21583 t25600))
(.right true 247500000000000000000000000
(.stop 95 t21602 t25599)
(.stop 95 t21602 t25600)))
(.left true 748028564453125000000000000
(.right true 247500000000000000000000000
(.stop 95 t21583 t25601)
(.stop 95 t21583 t25602))
(.right true 247500000000000000000000000
(.stop 95 t21602 t25601)
(.stop 95 t21602 t25602)))))
(.left false 968750000000000000000000000
(.right false 47187500000000000000000000
(.stop 95 t21605 t25583)
(.stop 127 t21605 t25585))
(.right false 47187500000000000000000000
(.left true 850401611328125000000000000
(.stop 95 t21588 t25583)
(.stop 95 t21581 t25583))
(.left true 850401611328125000000000000
(.stop 95 t21588 t25585)
(.stop 95 t21581 t25585)))))
(.left true 798051757812500000000000000
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 127 t21556 t25203)
(.stop 95 t21557 t25203))
(.left true 748028564453125000000000000
(.right true 247500000000000000000000000
(.stop 127 t21583 t25617)
(.stop 95 t21583 t25618))
(.right true 247500000000000000000000000
(.stop 95 t21602 t25617)
(.stop 95 t21602 t25618))))
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 127 t21556 t25204)
(.stop 127 t21557 t25204))
(.left true 748028564453125000000000000
(.right true 247500000000000000000000000
(.stop 127 t21583 t25621)
(.stop 95 t21583 t25622))
(.stop 191 t21602 t25204))))
(.right false 141562500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t21605 t25203)
(.left true 850401611328125000000000000
(.stop 95 t21588 t25203)
(.stop 95 t21581 t25203)))
(.left false 968750000000000000000000000
(.stop 127 t21605 t25204)
(.left true 850401611328125000000000000
(.stop 95 t21588 t25204)
(.stop 95 t21581 t25204))))))))
(.right false 283125000000000000000000000
(.left true 700332031250000000000000000
(.left false 937500000000000000000000000
(.right false 235937500000000000000000000
(.left true 611918945312500000000000000
(.left false 906250000000000000000000000
(.stop 127 t25822 t25189)
(.stop 127 t25823 t25189))
(.left false 906250000000000000000000000
(.stop 127 t21523 t25189)
(.left true 654962158203125000000000000
(.stop 127 t21525 t25189)
(.stop 127 t21526 t25189))))
(.left true 611918945312500000000000000
(.stop 159 t21520 t25190)
(.left false 906250000000000000000000000
(.stop 127 t21523 t25190)
(.stop 127 t21524 t25190))))
(.right false 235937500000000000000000000
(.left true 611918945312500000000000000
(.left false 968750000000000000000000000
(.stop 127 t21538 t25189)
(.stop 127 t21539 t25189))
(.left false 968750000000000000000000000
(.left true 654962158203125000000000000
(.stop 127 t21528 t25189)
(.stop 127 t21529 t25189))
(.left true 654962158203125000000000000
(.stop 127 t21532 t25189)
(.stop 127 t21540 t25189))))
(.left true 611918945312500000000000000
(.stop 159 t21527 t25190)
(.left false 968750000000000000000000000
(.stop 159 t21589 t25190)
(.stop 159 t21590 t25190)))))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right false 235937500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t21554 t25189)
(.left true 748028564453125000000000000
(.stop 95 t21549 t25189)
(.stop 95 t21550 t25189)))
(.left false 906250000000000000000000000
(.stop 127 t21554 t25190)
(.stop 127 t21555 t25190)))
(.right false 235937500000000000000000000
(.left false 906250000000000000000000000
(.stop 95 t21551 t25189)
(.stop 95 t21601 t25189))
(.stop 159 t21659 t25190)))
(.left true 798051757812500000000000000
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.left true 748028564453125000000000000
(.stop 127 t21556 t25189)
(.stop 95 t21557 t25189))
(.left true 748028564453125000000000000
(.stop 127 t21583 t25189)
(.stop 127 t21602 t25189)))
(.left false 968750000000000000000000000
(.stop 127 t21603 t25190)
(.stop 159 t21604 t25190)))
(.right false 235937500000000000000000000
(.left false 968750000000000000000000000
(.stop 95 t21605 t25189)
(.stop 127 t21606 t25189))
(.left false 968750000000000000000000000
(.stop 95 t21605 t25190)
(.stop 127 t21606 t25190))))))
(.left true 700332031250000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 159 t21520 t25191)
(.stop 127 t21520 t25192))
(.right false 330312500000000000000000000
(.stop 319 t21645 t25191)
(.stop 191 t21645 t25192)))
(.left true 611918945312500000000000000
(.right false 330312500000000000000000000
(.stop 127 t21527 t25191)
(.stop 127 t21527 t25192))
(.right false 330312500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t21589 t25191)
(.stop 127 t21590 t25191))
(.stop 159 t21648 t25192))))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.left false 906250000000000000000000000
(.stop 127 t21554 t25191)
(.stop 127 t21555 t25191))
(.stop 191 t21657 t25192))
(.right false 330312500000000000000000000
(.stop 127 t21659 t25191)
(.stop 127 t21659 t25192)))
(.left true 798051757812500000000000000
(.right false 330312500000000000000000000
(.left false 968750000000000000000000000
(.stop 127 t21603 t25191)
(.stop 127 t21604 t25191))
(.stop 159 t21658 t25192))
(.right false 330312500000000000000000000
(.stop 159 t21660 t25191)
(.stop 127 t21660 t25192))))))))
(.left false 875000000000000000000000000
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.left false 812500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t21615 t25184)
(.stop 47 t21616 t25184))
(.left true 1021411132812500000000000000
(.stop 95 t21617 t25184)
(.stop 47 t21618 t25184)))
(.left false 812500000000000000000000000
(.right false 283125000000000000000000000
(.stop 95 t21619 t25185)
(.stop 95 t21619 t25186))
(.right false 283125000000000000000000000
(.left true 1021411132812500000000000000
(.stop 63 t21617 t25185)
(.stop 47 t21618 t25185))
(.left true 1021411132812500000000000000
(.stop 63 t21617 t25186)
(.stop 47 t21618 t25186)))))
(.right false 188750000000000000000000000
(.stop 63 t21772 t25184)
(.left false 812500000000000000000000000
(.stop 47 t21620 t25573)
(.stop 47 t21621 t25573))))
(.left true 1147050781250000000000000000
(.right false 188750000000000000000000000
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.right false 94375000000000000000000000
(.stop 63 t21622 t25187)
(.stop 95 t21622 t25188))
(.stop 63 t21625 t25184))
(.left true 1021411132812500000000000000
(.right false 94375000000000000000000000
(.left false 968750000000000000000000000
(.stop 63 t21626 t25187)
(.stop 95 t21627 t25187))
(.left false 968750000000000000000000000
(.stop 95 t21626 t25188)
(.stop 95 t21627 t25188)))
(.stop 95 t21630 t25184)))
(.left false 937500000000000000000000000
(.right false 283125000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t21622 t25185)
(.stop 63 t21625 t25185))
(.left true 1021411132812500000000000000
(.stop 95 t21622 t25186)
(.stop 63 t21625 t25186)))
(.right false 283125000000000000000000000
(.left true 1021411132812500000000000000
(.right false 235937500000000000000000000
(.stop 95 t21681 t25189)
(.stop 95 t21681 t25190))
(.stop 63 t21630 t25185))
(.left true 1021411132812500000000000000
(.stop 127 t21681 t25186)
(.stop 63 t21630 t25186)))))
(.right false 188750000000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t21631 t25184)
(.stop 63 t21632 t25184))
(.left false 937500000000000000000000000
(.stop 63 t21631 t25573)
(.right false 283125000000000000000000000
(.stop 63 t21632 t25185)
(.stop 63 t21632 t25186))))))))
(.left true 532812500000000000000000000
(.right false 566250000000000000000000000
(.left false 875000000000000000000000000
(.right false 471875000000000000000000000
(.left true 309453125000000000000000000
(.right false 424687500000000000000000000
(.stop 159 t21485 t25209)
(.stop 159 t21485 t25210))
(.left true 402519531250000000000000000
(.right false 424687500000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t25995 t25209)
(.stop 127 t25996 t25209))
(.left false 812500000000000000000000000
(.stop 127 t25995 t25210)
(.stop 127 t25996 t25210)))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t21635 t25193)
(.stop 159 t21636 t25193))
(.right false 424687500000000000000000000
(.stop 159 t21488 t25209)
(.stop 159 t21488 t25210)))))
(.left true 309453125000000000000000000
(.right false 519062500000000000000000000
(.stop 159 t21485 t25623)
(.stop 159 t21485 t25624))
(.left true 402519531250000000000000000
(.left false 812500000000000000000000000
(.stop 191 t25995 t25194)
(.stop 159 t25996 t25194))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 159 t21635 t25194)
(.stop 159 t21636 t25194))
(.left true 463012695312500000000000000
(.stop 127 t21766 t25194)
(.stop 127 t21767 t25194))))))
(.right false 471875000000000000000000000
(.left true 309453125000000000000000000
(.right false 424687500000000000000000000
(.stop 159 t21491 t25209)
(.stop 159 t21491 t25210))
(.left true 402519531250000000000000000
(.right false 424687500000000000000000000
(.stop 255 t21492 t25209)
(.stop 191 t21492 t25210))
(.left false 937500000000000000000000000
(.right false 424687500000000000000000000
(.stop 127 t21493 t25209)
(.stop 127 t21493 t25210))
(.right false 424687500000000000000000000
(.stop 127 t21494 t25209)
(.stop 127 t21494 t25210)))))
(.left true 309453125000000000000000000
(.stop 255 t21491 t25194)
(.left true 402519531250000000000000000
(.left false 937500000000000000000000000
(.stop 159 t25997 t25194)
(.stop 159 t25998 t25194))
(.left false 937500000000000000000000000
(.stop 191 t21493 t25194)
(.stop 159 t21494 t25194))))))
(.left false 875000000000000000000000000
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.stop 191 t21485 t25201)
(.stop 159 t21485 t25202))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.stop 159 t25995 t25201)
(.stop 159 t25996 t25201))
(.stop 191 t21486 t25202))
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21635 t25201)
(.stop 159 t21636 t25201))
(.stop 255 t21488 t25201))
(.left false 812500000000000000000000000
(.left true 463012695312500000000000000
(.stop 127 t21635 t25202)
(.stop 159 t21636 t25202))
(.stop 191 t21488 t25202)))))
(.left true 309453125000000000000000000
(.right false 660625000000000000000000000
(.stop 159 t21491 t25201)
(.stop 127 t21491 t25202))
(.left true 402519531250000000000000000
(.right false 660625000000000000000000000
(.stop 191 t21492 t25201)
(.stop 159 t21492 t25202))
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t21493 t25201)
(.stop 127 t21494 t25201))
(.left false 937500000000000000000000000
(.stop 159 t21493 t25202)
(.stop 127 t21494 t25202)))))))
(.left true 905078125000000000000000000
(.right false 566250000000000000000000000
(.left false 875000000000000000000000000
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 424687500000000000000000000
(.stop 159 t21501 t25209)
(.stop 159 t21501 t25210))
(.right false 424687500000000000000000000
(.stop 127 t21502 t25209)
(.stop 159 t21502 t25210)))
(.left true 611918945312500000000000000
(.right false 424687500000000000000000000
(.stop 159 t21503 t25209)
(.stop 159 t21503 t25210))
(.right false 424687500000000000000000000
(.stop 159 t21508 t25209)
(.stop 191 t21508 t25210))))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 519062500000000000000000000
(.stop 159 t21501 t25623)
(.stop 191 t21501 t25624))
(.right false 519062500000000000000000000
(.stop 255 t21502 t25623)
(.stop 319 t21502 t25624)))
(.left true 611918945312500000000000000
(.right false 519062500000000000000000000
(.stop 159 t21503 t25623)
(.stop 159 t21503 t25624))
(.right false 519062500000000000000000000
(.stop 191 t21508 t25623)
(.stop 255 t21508 t25624)))))
(.right false 471875000000000000000000000
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.right false 424687500000000000000000000
(.stop 127 t21510 t25209)
(.stop 159 t21510 t25210))
(.stop 127 t21511 t25193))
(.left true 798051757812500000000000000
(.right false 424687500000000000000000000
(.stop 159 t21519 t25209)
(.stop 159 t21519 t25210))
(.stop 159 t21514 t25193)))
(.left false 812500000000000000000000000
(.left true 798051757812500000000000000
(.right false 519062500000000000000000000
(.stop 191 t21510 t25623)
(.stop 319 t21510 t25624))
(.stop 127 t21511 t25194))
(.left true 798051757812500000000000000
(.right false 519062500000000000000000000
(.stop 191 t21519 t25623)
(.stop 191 t21519 t25624))
(.stop 159 t21514 t25194)))))
(.left true 700332031250000000000000000
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.right false 424687500000000000000000000
(.stop 127 t21520 t25209)
(.stop 127 t21520 t25210))
(.right false 424687500000000000000000000
(.stop 159 t21645 t25209)
(.stop 159 t21645 t25210)))
(.left true 611918945312500000000000000
(.stop 191 t21527 t25193)
(.right false 424687500000000000000000000
(.stop 159 t21648 t25209)
(.stop 127 t21648 t25210))))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t21520 t25194)
(.right false 519062500000000000000000000
(.stop 159 t21645 t25623)
(.stop 159 t21645 t25624)))
(.left true 611918945312500000000000000
(.stop 127 t21527 t25194)
(.stop 255 t21648 t25194))))
(.right false 471875000000000000000000000
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right false 424687500000000000000000000
(.stop 159 t21657 t25209)
(.stop 159 t21657 t25210))
(.right false 424687500000000000000000000
(.stop 127 t21659 t25209)
(.stop 127 t21659 t25210)))
(.left true 798051757812500000000000000
(.right false 424687500000000000000000000
(.stop 127 t21658 t25209)
(.stop 127 t21658 t25210))
(.right false 424687500000000000000000000
(.stop 127 t21660 t25209)
(.stop 127 t21660 t25210))))
(.left false 937500000000000000000000000
(.left true 798051757812500000000000000
(.right false 519062500000000000000000000
(.stop 159 t21657 t25623)
(.stop 159 t21657 t25624))
(.stop 191 t21659 t25194))
(.left true 798051757812500000000000000
(.stop 255 t21658 t25194)
(.stop 191 t21660 t25194))))))
(.left false 875000000000000000000000000
(.left true 700332031250000000000000000
(.right false 660625000000000000000000000
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.right false 613437500000000000000000000
(.stop 255 t21501 t25898)
(.stop 255 t21501 t25899))
(.left true 654962158203125000000000000
(.right false 613437500000000000000000000
(.stop 191 t21667 t25898)
(.stop 191 t21667 t25899))
(.right false 613437500000000000000000000
(.stop 191 t21668 t25898)
(.stop 191 t21668 t25899))))
(.left true 611918945312500000000000000
(.stop 255 t21503 t25201)
(.right false 613437500000000000000000000
(.stop 255 t21508 t25898)
(.stop 255 t21508 t25899))))
(.left false 812500000000000000000000000
(.left true 611918945312500000000000000
(.left true 571202392578125000000000000
(.stop 159 t25827 t25202)
(.stop 255 t25828 t25202))
(.left true 654962158203125000000000000
(.left false 781250000000000000000000000
(.stop 191 t25829 t25202)
(.stop 159 t25830 t25202))
(.left false 781250000000000000000000000
(.stop 191 t25831 t25202)
(.stop 191 t25832 t25202))))
(.left true 611918945312500000000000000
(.stop 255 t21503 t25202)
(.left true 654962158203125000000000000
(.stop 191 t21768 t25202)
(.stop 255 t21769 t25202)))))
(.left false 812500000000000000000000000
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.left true 748028564453125000000000000
(.left false 781250000000000000000000000
(.stop 159 t25999 t25201)
(.stop 159 t26000 t25201))
(.stop 191 t21771 t25201))
(.stop 159 t21511 t25201))
(.left true 798051757812500000000000000
(.left true 748028564453125000000000000
(.left false 781250000000000000000000000
(.stop 191 t25999 t25202)
(.stop 159 t26000 t25202))
(.stop 255 t21771 t25202))
(.stop 191 t21511 t25202)))
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.left true 748028564453125000000000000
(.stop 255 t25833 t25201)
(.stop 191 t25834 t25201))
(.stop 159 t21514 t25201))
(.left true 798051757812500000000000000
(.left true 748028564453125000000000000
(.stop 255 t25833 t25202)
(.stop 191 t25834 t25202))
(.stop 191 t21514 t25202)))))
(.left true 700332031250000000000000000
(.right false 660625000000000000000000000
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t21520 t25201)
(.stop 319 t21645 t25201))
(.left true 611918945312500000000000000
(.stop 127 t21527 t25201)
(.stop 159 t21648 t25201)))
(.left false 937500000000000000000000000
(.left true 611918945312500000000000000
(.stop 159 t21520 t25202)
(.stop 255 t21645 t25202))
(.left true 611918945312500000000000000
(.stop 127 t21527 t25202)
(.stop 159 t21648 t25202))))
(.left false 937500000000000000000000000
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.stop 255 t21657 t25201)
(.stop 191 t21659 t25201))
(.left true 798051757812500000000000000
(.stop 191 t21657 t25202)
(.stop 159 t21659 t25202)))
(.right false 660625000000000000000000000
(.left true 798051757812500000000000000
(.stop 191 t21658 t25201)
(.stop 159 t21660 t25201))
(.left true 798051757812500000000000000
(.stop 159 t21658 t25202)
(.stop 159 t21660 t25202)))))))
(.left false 875000000000000000000000000
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 812500000000000000000000000
(.right false 471875000000000000000000000
(.stop 95 t21619 t25193)
(.stop 127 t21619 t25194))
(.right false 471875000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t21617 t25193)
(.stop 47 t21618 t25193))
(.left true 1021411132812500000000000000
(.stop 95 t21617 t25194)
(.stop 63 t21618 t25194))))
(.left false 812500000000000000000000000
(.stop 47 t21620 t25575)
(.stop 47 t21621 t25575)))
(.left true 1147050781250000000000000000
(.left false 812500000000000000000000000
(.left true 1021411132812500000000000000
(.stop 127 t21615 t25217)
(.stop 63 t21616 t25217))
(.left true 1021411132812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t21617 t25201)
(.stop 95 t21617 t25202))
(.stop 63 t21618 t25217)))
(.stop 95 t21772 t25217)))
(.right false 566250000000000000000000000
(.left true 1147050781250000000000000000
(.left false 937500000000000000000000000
(.right false 471875000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t21622 t25193)
(.stop 63 t21625 t25193))
(.left true 1021411132812500000000000000
(.stop 95 t21622 t25194)
(.stop 63 t21625 t25194)))
(.right false 471875000000000000000000000
(.left true 1021411132812500000000000000
(.stop 95 t21681 t25193)
(.stop 63 t21630 t25193))
(.left true 1021411132812500000000000000
(.stop 95 t21681 t25194)
(.stop 63 t21630 t25194))))
(.left false 937500000000000000000000000
(.stop 63 t21631 t25575)
(.stop 95 t21632 t25575)))
(.left true 1147050781250000000000000000
(.left false 937500000000000000000000000
(.left true 1021411132812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t21622 t25201)
(.stop 95 t21622 t25202))
(.stop 95 t21625 t25217))
(.left true 1021411132812500000000000000
(.right false 660625000000000000000000000
(.stop 95 t21681 t25201)
(.stop 95 t21681 t25202))
(.stop 95 t21630 t25217)))
(.left false 937500000000000000000000000
(.stop 63 t21631 t25217)
(.stop 63 t21632 t25217)))))))))
(.left false 750000000000000000000000000
(.left true 2915312500000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left false 625000000000000000000000000
(.stop 31 t21684 t25574)
(.left true 1742675781250000000000000000
(.stop 31 t21687 t25574)
(.stop 23 t21688 t25574)))
(.left false 625000000000000000000000000
(.left true 1742675781250000000000000000
(.stop 31 t21685 t25576)
(.stop 23 t21686 t25576))
(.left true 1742675781250000000000000000
(.stop 47 t21687 t25576)
(.stop 23 t21688 t25576))))
(.left false 625000000000000000000000000
(.right false 377500000000000000000000000
(.stop 23 t21689 t25574)
(.stop 23 t21689 t25576))
(.right false 377500000000000000000000000
(.stop 23 t21690 t25574)
(.stop 23 t21690 t25576))))
(.left true 3883203125000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t21691 t25577)
(.stop 23 t21692 t25577))
(.left false 625000000000000000000000000
(.stop 15 t21693 t25577)
(.stop 15 t21694 t25577))))
(.left true 2915312500000000000000000000
(.left false 875000000000000000000000000
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.stop 47 t21695 t25574)
(.stop 23 t21696 t25574))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.stop 31 t21695 t25575)
(.stop 31 t21695 t25217))
(.stop 31 t21696 t25576)))
(.right false 377500000000000000000000000
(.stop 31 t21697 t25574)
(.stop 23 t21697 t25576)))
(.left true 2096328125000000000000000000
(.right false 377500000000000000000000000
(.left true 1742675781250000000000000000
(.left false 937500000000000000000000000
(.stop 47 t21698 t25574)
(.stop 47 t21699 t25574))
(.stop 31 t21700 t25574))
(.left true 1742675781250000000000000000
(.right false 566250000000000000000000000
(.stop 47 t21773 t25575)
(.stop 47 t21773 t25217))
(.stop 31 t21700 t25576)))
(.right false 377500000000000000000000000
(.left true 2487207031250000000000000000
(.stop 23 t21701 t25574)
(.stop 23 t21702 t25574))
(.left true 2487207031250000000000000000
(.stop 23 t21701 t25576)
(.stop 23 t21702 t25576)))))
(.left false 875000000000000000000000000
(.left true 3883203125000000000000000000
(.left true 3380644531250000000000000000
(.stop 15 t21774 t25577)
(.stop 15 t21775 t25577))
(.stop 23 t21704 t25577))
(.left true 3883203125000000000000000000
(.left true 3380644531250000000000000000
(.stop 23 t21705 t25577)
(.stop 15 t21706 t25577))
(.left true 4422988281250000000000000000
(.stop 15 t21707 t25577)
(.stop 15 t21708 t25577))))))))

theorem tree00_ok : Route.test 92 359 61104327457315 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R050
