import Subthree.CheckedTree
import Subthree.Sides.Part331
import Subthree.Sides.Part332
import Subthree.Sides.Part333
import Subthree.Sides.Part335
import Subthree.Sides.Part337
import Subthree.Sides.Part338
import Subthree.Sides.Part349
import Subthree.Sides.Part350
import Subthree.Sides.Part351
import Subthree.Sides.Part352

/-! All 2020 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R055
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b4,9,4,-62,73887263,51993542796367⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨180,92,0,620⟩
def gy : Grid := ⟨80,92,0,0⟩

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

def t28161 : Card gx false := ⟨Group349.side28161,Group349.side28161_sound⟩
def t26729 : Card gy true := ⟨Group331.side26729,Group331.side26729_sound⟩
def t28162 : Card gx false := ⟨Group349.side28162,Group349.side28162_sound⟩
def t26672 : Card gy true := ⟨Group331.side26672,Group331.side26672_sound⟩
def t26673 : Card gy true := ⟨Group331.side26673,Group331.side26673_sound⟩
def t26678 : Card gy true := ⟨Group331.side26678,Group331.side26678_sound⟩
def t26679 : Card gy true := ⟨Group331.side26679,Group331.side26679_sound⟩
def t28163 : Card gx false := ⟨Group349.side28163,Group349.side28163_sound⟩
def t28164 : Card gx false := ⟨Group349.side28164,Group349.side28164_sound⟩
def t26692 : Card gy true := ⟨Group331.side26692,Group331.side26692_sound⟩
def t26693 : Card gy true := ⟨Group331.side26693,Group331.side26693_sound⟩
def t28165 : Card gx false := ⟨Group349.side28165,Group349.side28165_sound⟩
def t26784 : Card gy true := ⟨Group332.side26784,Group332.side26784_sound⟩
def t26785 : Card gy true := ⟨Group332.side26785,Group332.side26785_sound⟩
def t28166 : Card gx false := ⟨Group349.side28166,Group349.side28166_sound⟩
def t28167 : Card gx false := ⟨Group349.side28167,Group349.side28167_sound⟩
def t28168 : Card gx false := ⟨Group349.side28168,Group349.side28168_sound⟩
def t28169 : Card gx false := ⟨Group349.side28169,Group349.side28169_sound⟩
def t26681 : Card gy true := ⟨Group331.side26681,Group331.side26681_sound⟩
def t28170 : Card gx false := ⟨Group349.side28170,Group349.side28170_sound⟩
def t28171 : Card gx false := ⟨Group349.side28171,Group349.side28171_sound⟩
def t28172 : Card gx false := ⟨Group349.side28172,Group349.side28172_sound⟩
def t28173 : Card gx false := ⟨Group349.side28173,Group349.side28173_sound⟩
def t28174 : Card gx false := ⟨Group349.side28174,Group349.side28174_sound⟩
def t28175 : Card gx false := ⟨Group349.side28175,Group349.side28175_sound⟩
def t28176 : Card gx false := ⟨Group349.side28176,Group349.side28176_sound⟩
def t26871 : Card gy true := ⟨Group332.side26871,Group332.side26871_sound⟩
def t28177 : Card gx false := ⟨Group349.side28177,Group349.side28177_sound⟩
def t26872 : Card gy true := ⟨Group332.side26872,Group332.side26872_sound⟩
def t28178 : Card gx false := ⟨Group349.side28178,Group349.side28178_sound⟩
def t28179 : Card gx false := ⟨Group349.side28179,Group349.side28179_sound⟩
def t28180 : Card gx false := ⟨Group349.side28180,Group349.side28180_sound⟩
def t26685 : Card gy true := ⟨Group331.side26685,Group331.side26685_sound⟩
def t26687 : Card gy true := ⟨Group331.side26687,Group331.side26687_sound⟩
def t28181 : Card gx false := ⟨Group349.side28181,Group349.side28181_sound⟩
def t28182 : Card gx false := ⟨Group349.side28182,Group349.side28182_sound⟩
def t28183 : Card gx false := ⟨Group349.side28183,Group349.side28183_sound⟩
def t28184 : Card gx false := ⟨Group349.side28184,Group349.side28184_sound⟩
def t28185 : Card gx false := ⟨Group349.side28185,Group349.side28185_sound⟩
def t28186 : Card gx false := ⟨Group349.side28186,Group349.side28186_sound⟩
def t28187 : Card gx false := ⟨Group349.side28187,Group349.side28187_sound⟩
def t26875 : Card gy true := ⟨Group332.side26875,Group332.side26875_sound⟩
def t28188 : Card gx false := ⟨Group349.side28188,Group349.side28188_sound⟩
def t28189 : Card gx false := ⟨Group349.side28189,Group349.side28189_sound⟩
def t26701 : Card gy true := ⟨Group331.side26701,Group331.side26701_sound⟩
def t28190 : Card gx false := ⟨Group349.side28190,Group349.side28190_sound⟩
def t28191 : Card gx false := ⟨Group349.side28191,Group349.side28191_sound⟩
def t28192 : Card gx false := ⟨Group349.side28192,Group349.side28192_sound⟩
def t28193 : Card gx false := ⟨Group349.side28193,Group349.side28193_sound⟩
def t28194 : Card gx false := ⟨Group349.side28194,Group349.side28194_sound⟩
def t28195 : Card gx false := ⟨Group349.side28195,Group349.side28195_sound⟩
def t28196 : Card gx false := ⟨Group349.side28196,Group349.side28196_sound⟩
def t28197 : Card gx false := ⟨Group349.side28197,Group349.side28197_sound⟩
def t28198 : Card gx false := ⟨Group349.side28198,Group349.side28198_sound⟩
def t28199 : Card gx false := ⟨Group349.side28199,Group349.side28199_sound⟩
def t28200 : Card gx false := ⟨Group349.side28200,Group349.side28200_sound⟩
def t28201 : Card gy true := ⟨Group349.side28201,Group349.side28201_sound⟩
def t28202 : Card gy true := ⟨Group349.side28202,Group349.side28202_sound⟩
def t28203 : Card gx false := ⟨Group349.side28203,Group349.side28203_sound⟩
def t28204 : Card gx false := ⟨Group349.side28204,Group349.side28204_sound⟩
def t26876 : Card gy true := ⟨Group332.side26876,Group332.side26876_sound⟩
def t28205 : Card gx false := ⟨Group349.side28205,Group349.side28205_sound⟩
def t28206 : Card gx false := ⟨Group349.side28206,Group349.side28206_sound⟩
def t28207 : Card gx false := ⟨Group349.side28207,Group349.side28207_sound⟩
def t28208 : Card gx false := ⟨Group349.side28208,Group349.side28208_sound⟩
def t28209 : Card gx false := ⟨Group349.side28209,Group349.side28209_sound⟩
def t26770 : Card gy true := ⟨Group331.side26770,Group331.side26770_sound⟩
def t26771 : Card gy true := ⟨Group331.side26771,Group331.side26771_sound⟩
def t26704 : Card gy true := ⟨Group331.side26704,Group331.side26704_sound⟩
def t26705 : Card gy true := ⟨Group331.side26705,Group331.side26705_sound⟩
def t27315 : Card gy true := ⟨Group337.side27315,Group337.side27315_sound⟩
def t26708 : Card gy true := ⟨Group331.side26708,Group331.side26708_sound⟩
def t26709 : Card gy true := ⟨Group331.side26709,Group331.side26709_sound⟩
def t26715 : Card gy true := ⟨Group331.side26715,Group331.side26715_sound⟩
def t26716 : Card gy true := ⟨Group331.side26716,Group331.side26716_sound⟩
def t28210 : Card gx false := ⟨Group349.side28210,Group349.side28210_sound⟩
def t28211 : Card gx false := ⟨Group349.side28211,Group349.side28211_sound⟩
def t28212 : Card gx false := ⟨Group349.side28212,Group349.side28212_sound⟩
def t26706 : Card gy true := ⟨Group331.side26706,Group331.side26706_sound⟩
def t26707 : Card gy true := ⟨Group331.side26707,Group331.side26707_sound⟩
def t28213 : Card gx false := ⟨Group349.side28213,Group349.side28213_sound⟩
def t28214 : Card gx false := ⟨Group349.side28214,Group349.side28214_sound⟩
def t28215 : Card gx false := ⟨Group349.side28215,Group349.side28215_sound⟩
def t28216 : Card gx false := ⟨Group349.side28216,Group349.side28216_sound⟩
def t28217 : Card gx false := ⟨Group349.side28217,Group349.side28217_sound⟩
def t28218 : Card gx false := ⟨Group349.side28218,Group349.side28218_sound⟩
def t28219 : Card gx false := ⟨Group349.side28219,Group349.side28219_sound⟩
def t28220 : Card gx false := ⟨Group349.side28220,Group349.side28220_sound⟩
def t28221 : Card gx false := ⟨Group349.side28221,Group349.side28221_sound⟩
def t28222 : Card gx false := ⟨Group349.side28222,Group349.side28222_sound⟩
def t28223 : Card gx false := ⟨Group349.side28223,Group349.side28223_sound⟩
def t26677 : Card gy true := ⟨Group331.side26677,Group331.side26677_sound⟩
def t28224 : Card gx false := ⟨Group349.side28224,Group349.side28224_sound⟩
def t26773 : Card gy true := ⟨Group331.side26773,Group331.side26773_sound⟩
def t26774 : Card gy true := ⟨Group332.side26774,Group332.side26774_sound⟩
def t28225 : Card gx false := ⟨Group349.side28225,Group349.side28225_sound⟩
def t28226 : Card gx false := ⟨Group349.side28226,Group349.side28226_sound⟩
def t28227 : Card gx false := ⟨Group349.side28227,Group349.side28227_sound⟩
def t28228 : Card gx false := ⟨Group349.side28228,Group349.side28228_sound⟩
def t28229 : Card gx false := ⟨Group349.side28229,Group349.side28229_sound⟩
def t28230 : Card gx false := ⟨Group349.side28230,Group349.side28230_sound⟩
def t28231 : Card gx false := ⟨Group349.side28231,Group349.side28231_sound⟩
def t28232 : Card gx false := ⟨Group349.side28232,Group349.side28232_sound⟩
def t28233 : Card gx false := ⟨Group349.side28233,Group349.side28233_sound⟩
def t28234 : Card gx false := ⟨Group349.side28234,Group349.side28234_sound⟩
def t28235 : Card gy true := ⟨Group349.side28235,Group349.side28235_sound⟩
def t28236 : Card gy true := ⟨Group349.side28236,Group349.side28236_sound⟩
def t28237 : Card gx false := ⟨Group349.side28237,Group349.side28237_sound⟩
def t28238 : Card gx false := ⟨Group349.side28238,Group349.side28238_sound⟩
def t28239 : Card gx false := ⟨Group349.side28239,Group349.side28239_sound⟩
def t28240 : Card gx false := ⟨Group349.side28240,Group349.side28240_sound⟩
def t28241 : Card gx false := ⟨Group349.side28241,Group349.side28241_sound⟩
def t28242 : Card gx false := ⟨Group349.side28242,Group349.side28242_sound⟩
def t28243 : Card gx false := ⟨Group349.side28243,Group349.side28243_sound⟩
def t28244 : Card gx false := ⟨Group349.side28244,Group349.side28244_sound⟩
def t28245 : Card gx false := ⟨Group349.side28245,Group349.side28245_sound⟩
def t28246 : Card gx false := ⟨Group349.side28246,Group349.side28246_sound⟩
def t28247 : Card gx false := ⟨Group349.side28247,Group349.side28247_sound⟩
def t28248 : Card gx false := ⟨Group349.side28248,Group349.side28248_sound⟩
def t28249 : Card gx false := ⟨Group349.side28249,Group349.side28249_sound⟩
def t28250 : Card gx false := ⟨Group349.side28250,Group349.side28250_sound⟩
def t28251 : Card gx false := ⟨Group349.side28251,Group349.side28251_sound⟩
def t28252 : Card gx false := ⟨Group349.side28252,Group349.side28252_sound⟩
def t28253 : Card gx false := ⟨Group349.side28253,Group349.side28253_sound⟩
def t28254 : Card gx false := ⟨Group349.side28254,Group349.side28254_sound⟩
def t28255 : Card gx false := ⟨Group349.side28255,Group349.side28255_sound⟩
def t26912 : Card gy true := ⟨Group333.side26912,Group333.side26912_sound⟩
def t27093 : Card gy true := ⟨Group335.side27093,Group335.side27093_sound⟩
def t28256 : Card gx false := ⟨Group349.side28256,Group349.side28256_sound⟩
def t28257 : Card gx false := ⟨Group349.side28257,Group349.side28257_sound⟩
def t28258 : Card gx false := ⟨Group349.side28258,Group349.side28258_sound⟩
def t28259 : Card gx false := ⟨Group349.side28259,Group349.side28259_sound⟩
def t28260 : Card gx false := ⟨Group349.side28260,Group349.side28260_sound⟩
def t28261 : Card gx false := ⟨Group349.side28261,Group349.side28261_sound⟩
def t26781 : Card gy true := ⟨Group332.side26781,Group332.side26781_sound⟩
def t28262 : Card gx false := ⟨Group349.side28262,Group349.side28262_sound⟩
def t28263 : Card gx false := ⟨Group349.side28263,Group349.side28263_sound⟩
def t28264 : Card gx false := ⟨Group349.side28264,Group349.side28264_sound⟩
def t28265 : Card gx false := ⟨Group349.side28265,Group349.side28265_sound⟩
def t28266 : Card gx false := ⟨Group349.side28266,Group349.side28266_sound⟩
def t28267 : Card gx false := ⟨Group349.side28267,Group349.side28267_sound⟩
def t28268 : Card gx false := ⟨Group349.side28268,Group349.side28268_sound⟩
def t28269 : Card gx false := ⟨Group349.side28269,Group349.side28269_sound⟩
def t28270 : Card gx false := ⟨Group349.side28270,Group349.side28270_sound⟩
def t28271 : Card gx false := ⟨Group349.side28271,Group349.side28271_sound⟩
def t28272 : Card gx false := ⟨Group349.side28272,Group349.side28272_sound⟩
def t28273 : Card gx false := ⟨Group349.side28273,Group349.side28273_sound⟩
def t28274 : Card gx false := ⟨Group349.side28274,Group349.side28274_sound⟩
def t28275 : Card gx false := ⟨Group349.side28275,Group349.side28275_sound⟩
def t28276 : Card gx false := ⟨Group349.side28276,Group349.side28276_sound⟩
def t28277 : Card gx false := ⟨Group349.side28277,Group349.side28277_sound⟩
def t28278 : Card gx false := ⟨Group349.side28278,Group349.side28278_sound⟩
def t28279 : Card gx false := ⟨Group349.side28279,Group349.side28279_sound⟩
def t28280 : Card gx false := ⟨Group349.side28280,Group349.side28280_sound⟩
def t28281 : Card gx false := ⟨Group349.side28281,Group349.side28281_sound⟩
def t28282 : Card gx false := ⟨Group349.side28282,Group349.side28282_sound⟩
def t28283 : Card gx false := ⟨Group349.side28283,Group349.side28283_sound⟩
def t28284 : Card gx false := ⟨Group349.side28284,Group349.side28284_sound⟩
def t28285 : Card gx false := ⟨Group349.side28285,Group349.side28285_sound⟩
def t26924 : Card gy true := ⟨Group333.side26924,Group333.side26924_sound⟩
def t28286 : Card gx false := ⟨Group349.side28286,Group349.side28286_sound⟩
def t28287 : Card gx false := ⟨Group349.side28287,Group349.side28287_sound⟩
def t28288 : Card gx false := ⟨Group349.side28288,Group349.side28288_sound⟩
def t28289 : Card gx false := ⟨Group349.side28289,Group349.side28289_sound⟩
def t28290 : Card gx false := ⟨Group349.side28290,Group349.side28290_sound⟩
def t28291 : Card gx false := ⟨Group349.side28291,Group349.side28291_sound⟩
def t28292 : Card gx false := ⟨Group349.side28292,Group349.side28292_sound⟩
def t28293 : Card gx false := ⟨Group349.side28293,Group349.side28293_sound⟩
def t28294 : Card gx false := ⟨Group349.side28294,Group349.side28294_sound⟩
def t28295 : Card gx false := ⟨Group349.side28295,Group349.side28295_sound⟩
def t28296 : Card gx false := ⟨Group349.side28296,Group349.side28296_sound⟩
def t28297 : Card gx false := ⟨Group349.side28297,Group349.side28297_sound⟩
def t28298 : Card gx false := ⟨Group349.side28298,Group349.side28298_sound⟩
def t28299 : Card gx false := ⟨Group349.side28299,Group349.side28299_sound⟩
def t28300 : Card gx false := ⟨Group349.side28300,Group349.side28300_sound⟩
def t28301 : Card gx false := ⟨Group349.side28301,Group349.side28301_sound⟩
def t28302 : Card gx false := ⟨Group349.side28302,Group349.side28302_sound⟩
def t28303 : Card gx false := ⟨Group349.side28303,Group349.side28303_sound⟩
def t28304 : Card gx false := ⟨Group349.side28304,Group349.side28304_sound⟩
def t28305 : Card gx false := ⟨Group349.side28305,Group349.side28305_sound⟩
def t28306 : Card gx false := ⟨Group349.side28306,Group349.side28306_sound⟩
def t28307 : Card gx false := ⟨Group350.side28307,Group350.side28307_sound⟩
def t28308 : Card gx false := ⟨Group350.side28308,Group350.side28308_sound⟩
def t28309 : Card gx false := ⟨Group350.side28309,Group350.side28309_sound⟩
def t28310 : Card gx false := ⟨Group350.side28310,Group350.side28310_sound⟩
def t28311 : Card gx false := ⟨Group350.side28311,Group350.side28311_sound⟩
def t28312 : Card gx false := ⟨Group350.side28312,Group350.side28312_sound⟩
def t28313 : Card gx false := ⟨Group350.side28313,Group350.side28313_sound⟩
def t28314 : Card gx false := ⟨Group350.side28314,Group350.side28314_sound⟩
def t28315 : Card gx false := ⟨Group350.side28315,Group350.side28315_sound⟩
def t28316 : Card gx false := ⟨Group350.side28316,Group350.side28316_sound⟩
def t28317 : Card gx false := ⟨Group350.side28317,Group350.side28317_sound⟩
def t28318 : Card gx false := ⟨Group350.side28318,Group350.side28318_sound⟩
def t28319 : Card gx false := ⟨Group350.side28319,Group350.side28319_sound⟩
def t28320 : Card gx false := ⟨Group350.side28320,Group350.side28320_sound⟩
def t28321 : Card gx false := ⟨Group350.side28321,Group350.side28321_sound⟩
def t28322 : Card gx false := ⟨Group350.side28322,Group350.side28322_sound⟩
def t28323 : Card gx false := ⟨Group350.side28323,Group350.side28323_sound⟩
def t28324 : Card gx false := ⟨Group350.side28324,Group350.side28324_sound⟩
def t28325 : Card gx false := ⟨Group350.side28325,Group350.side28325_sound⟩
def t28326 : Card gx false := ⟨Group350.side28326,Group350.side28326_sound⟩
def t28327 : Card gx false := ⟨Group350.side28327,Group350.side28327_sound⟩
def t28328 : Card gx false := ⟨Group350.side28328,Group350.side28328_sound⟩
def t28329 : Card gx false := ⟨Group350.side28329,Group350.side28329_sound⟩
def t28330 : Card gx false := ⟨Group350.side28330,Group350.side28330_sound⟩
def t28331 : Card gx false := ⟨Group350.side28331,Group350.side28331_sound⟩
def t28332 : Card gx false := ⟨Group350.side28332,Group350.side28332_sound⟩
def t28333 : Card gx false := ⟨Group350.side28333,Group350.side28333_sound⟩
def t28334 : Card gx false := ⟨Group350.side28334,Group350.side28334_sound⟩
def t28335 : Card gx false := ⟨Group350.side28335,Group350.side28335_sound⟩
def t28336 : Card gx false := ⟨Group350.side28336,Group350.side28336_sound⟩
def t28337 : Card gx false := ⟨Group350.side28337,Group350.side28337_sound⟩
def t28338 : Card gx false := ⟨Group350.side28338,Group350.side28338_sound⟩
def t28339 : Card gx false := ⟨Group350.side28339,Group350.side28339_sound⟩
def t26782 : Card gy true := ⟨Group332.side26782,Group332.side26782_sound⟩
def t28340 : Card gx false := ⟨Group350.side28340,Group350.side28340_sound⟩
def t28341 : Card gx false := ⟨Group350.side28341,Group350.side28341_sound⟩
def t28342 : Card gx false := ⟨Group350.side28342,Group350.side28342_sound⟩
def t28343 : Card gx false := ⟨Group350.side28343,Group350.side28343_sound⟩
def t28344 : Card gx false := ⟨Group350.side28344,Group350.side28344_sound⟩
def t28345 : Card gx false := ⟨Group350.side28345,Group350.side28345_sound⟩
def t28346 : Card gx false := ⟨Group350.side28346,Group350.side28346_sound⟩
def t28347 : Card gx false := ⟨Group350.side28347,Group350.side28347_sound⟩
def t28348 : Card gx false := ⟨Group350.side28348,Group350.side28348_sound⟩
def t28349 : Card gx false := ⟨Group350.side28349,Group350.side28349_sound⟩
def t28350 : Card gx false := ⟨Group350.side28350,Group350.side28350_sound⟩
def t28351 : Card gx false := ⟨Group350.side28351,Group350.side28351_sound⟩
def t28352 : Card gx false := ⟨Group350.side28352,Group350.side28352_sound⟩
def t28353 : Card gx false := ⟨Group350.side28353,Group350.side28353_sound⟩
def t28354 : Card gx false := ⟨Group350.side28354,Group350.side28354_sound⟩
def t28355 : Card gx false := ⟨Group350.side28355,Group350.side28355_sound⟩
def t28356 : Card gx false := ⟨Group350.side28356,Group350.side28356_sound⟩
def t28357 : Card gx false := ⟨Group350.side28357,Group350.side28357_sound⟩
def t28358 : Card gx false := ⟨Group350.side28358,Group350.side28358_sound⟩
def t28359 : Card gx false := ⟨Group350.side28359,Group350.side28359_sound⟩
def t28360 : Card gx false := ⟨Group350.side28360,Group350.side28360_sound⟩
def t28361 : Card gx false := ⟨Group350.side28361,Group350.side28361_sound⟩
def t28362 : Card gx false := ⟨Group350.side28362,Group350.side28362_sound⟩
def t28363 : Card gx false := ⟨Group350.side28363,Group350.side28363_sound⟩
def t28364 : Card gx false := ⟨Group350.side28364,Group350.side28364_sound⟩
def t28365 : Card gx false := ⟨Group350.side28365,Group350.side28365_sound⟩
def t28366 : Card gx false := ⟨Group350.side28366,Group350.side28366_sound⟩
def t28367 : Card gx false := ⟨Group350.side28367,Group350.side28367_sound⟩
def t28368 : Card gx false := ⟨Group350.side28368,Group350.side28368_sound⟩
def t28369 : Card gx false := ⟨Group350.side28369,Group350.side28369_sound⟩
def t28370 : Card gx false := ⟨Group350.side28370,Group350.side28370_sound⟩
def t28371 : Card gx false := ⟨Group350.side28371,Group350.side28371_sound⟩
def t28372 : Card gx false := ⟨Group350.side28372,Group350.side28372_sound⟩
def t28373 : Card gx false := ⟨Group350.side28373,Group350.side28373_sound⟩
def t28374 : Card gx false := ⟨Group350.side28374,Group350.side28374_sound⟩
def t28375 : Card gx false := ⟨Group350.side28375,Group350.side28375_sound⟩
def t28376 : Card gx false := ⟨Group350.side28376,Group350.side28376_sound⟩
def t28377 : Card gx false := ⟨Group350.side28377,Group350.side28377_sound⟩
def t26680 : Card gy true := ⟨Group331.side26680,Group331.side26680_sound⟩
def t28378 : Card gx false := ⟨Group350.side28378,Group350.side28378_sound⟩
def t28379 : Card gx false := ⟨Group350.side28379,Group350.side28379_sound⟩
def t28380 : Card gx false := ⟨Group350.side28380,Group350.side28380_sound⟩
def t28381 : Card gx false := ⟨Group350.side28381,Group350.side28381_sound⟩
def t28382 : Card gx false := ⟨Group350.side28382,Group350.side28382_sound⟩
def t28383 : Card gx false := ⟨Group350.side28383,Group350.side28383_sound⟩
def t28384 : Card gx false := ⟨Group350.side28384,Group350.side28384_sound⟩
def t28385 : Card gx false := ⟨Group350.side28385,Group350.side28385_sound⟩
def t28386 : Card gx false := ⟨Group350.side28386,Group350.side28386_sound⟩
def t28387 : Card gx false := ⟨Group350.side28387,Group350.side28387_sound⟩
def t28388 : Card gx false := ⟨Group350.side28388,Group350.side28388_sound⟩
def t28389 : Card gx false := ⟨Group350.side28389,Group350.side28389_sound⟩
def t28390 : Card gx false := ⟨Group350.side28390,Group350.side28390_sound⟩
def t28391 : Card gx false := ⟨Group350.side28391,Group350.side28391_sound⟩
def t28392 : Card gx false := ⟨Group350.side28392,Group350.side28392_sound⟩
def t28393 : Card gx false := ⟨Group350.side28393,Group350.side28393_sound⟩
def t28394 : Card gx false := ⟨Group350.side28394,Group350.side28394_sound⟩
def t28395 : Card gx false := ⟨Group350.side28395,Group350.side28395_sound⟩
def t28396 : Card gx false := ⟨Group350.side28396,Group350.side28396_sound⟩
def t28397 : Card gx false := ⟨Group350.side28397,Group350.side28397_sound⟩
def t28398 : Card gx false := ⟨Group350.side28398,Group350.side28398_sound⟩
def t28399 : Card gx false := ⟨Group350.side28399,Group350.side28399_sound⟩
def t28400 : Card gx false := ⟨Group350.side28400,Group350.side28400_sound⟩
def t28401 : Card gx false := ⟨Group350.side28401,Group350.side28401_sound⟩
def t28402 : Card gx false := ⟨Group350.side28402,Group350.side28402_sound⟩
def t28403 : Card gx false := ⟨Group350.side28403,Group350.side28403_sound⟩
def t28404 : Card gx false := ⟨Group350.side28404,Group350.side28404_sound⟩
def t28405 : Card gx false := ⟨Group350.side28405,Group350.side28405_sound⟩
def t28406 : Card gx false := ⟨Group350.side28406,Group350.side28406_sound⟩
def t28407 : Card gx false := ⟨Group350.side28407,Group350.side28407_sound⟩
def t28408 : Card gx false := ⟨Group350.side28408,Group350.side28408_sound⟩
def t28409 : Card gx false := ⟨Group350.side28409,Group350.side28409_sound⟩
def t28410 : Card gx false := ⟨Group350.side28410,Group350.side28410_sound⟩
def t28411 : Card gx false := ⟨Group350.side28411,Group350.side28411_sound⟩
def t28412 : Card gx false := ⟨Group350.side28412,Group350.side28412_sound⟩
def t28413 : Card gx false := ⟨Group350.side28413,Group350.side28413_sound⟩
def t28414 : Card gx false := ⟨Group350.side28414,Group350.side28414_sound⟩
def t28415 : Card gx false := ⟨Group350.side28415,Group350.side28415_sound⟩
def t28416 : Card gx false := ⟨Group350.side28416,Group350.side28416_sound⟩
def t28417 : Card gx false := ⟨Group350.side28417,Group350.side28417_sound⟩
def t28418 : Card gx false := ⟨Group350.side28418,Group350.side28418_sound⟩
def t28419 : Card gx false := ⟨Group350.side28419,Group350.side28419_sound⟩
def t28420 : Card gx false := ⟨Group350.side28420,Group350.side28420_sound⟩
def t28421 : Card gx false := ⟨Group350.side28421,Group350.side28421_sound⟩
def t28422 : Card gx false := ⟨Group350.side28422,Group350.side28422_sound⟩
def t28423 : Card gx false := ⟨Group350.side28423,Group350.side28423_sound⟩
def t28424 : Card gx false := ⟨Group350.side28424,Group350.side28424_sound⟩
def t28425 : Card gx false := ⟨Group350.side28425,Group350.side28425_sound⟩
def t28426 : Card gx false := ⟨Group350.side28426,Group350.side28426_sound⟩
def t28427 : Card gx false := ⟨Group350.side28427,Group350.side28427_sound⟩
def t28428 : Card gx false := ⟨Group350.side28428,Group350.side28428_sound⟩
def t26733 : Card gy true := ⟨Group331.side26733,Group331.side26733_sound⟩
def t28429 : Card gx false := ⟨Group350.side28429,Group350.side28429_sound⟩
def t28430 : Card gx false := ⟨Group350.side28430,Group350.side28430_sound⟩
def t28431 : Card gx false := ⟨Group350.side28431,Group350.side28431_sound⟩
def t28432 : Card gx false := ⟨Group350.side28432,Group350.side28432_sound⟩
def t28433 : Card gx false := ⟨Group350.side28433,Group350.side28433_sound⟩
def t28434 : Card gx false := ⟨Group350.side28434,Group350.side28434_sound⟩
def t28435 : Card gx false := ⟨Group350.side28435,Group350.side28435_sound⟩
def t28436 : Card gx false := ⟨Group350.side28436,Group350.side28436_sound⟩
def t28437 : Card gx false := ⟨Group350.side28437,Group350.side28437_sound⟩
def t28438 : Card gx false := ⟨Group350.side28438,Group350.side28438_sound⟩
def t28439 : Card gx false := ⟨Group350.side28439,Group350.side28439_sound⟩
def t28440 : Card gx false := ⟨Group350.side28440,Group350.side28440_sound⟩
def t28441 : Card gx false := ⟨Group350.side28441,Group350.side28441_sound⟩
def t28442 : Card gx false := ⟨Group350.side28442,Group350.side28442_sound⟩
def t28443 : Card gx false := ⟨Group350.side28443,Group350.side28443_sound⟩
def t28444 : Card gx false := ⟨Group350.side28444,Group350.side28444_sound⟩
def t28445 : Card gx false := ⟨Group350.side28445,Group350.side28445_sound⟩
def t28446 : Card gx false := ⟨Group350.side28446,Group350.side28446_sound⟩
def t28447 : Card gx false := ⟨Group350.side28447,Group350.side28447_sound⟩
def t28448 : Card gx false := ⟨Group350.side28448,Group350.side28448_sound⟩
def t28449 : Card gx false := ⟨Group350.side28449,Group350.side28449_sound⟩
def t28450 : Card gx false := ⟨Group350.side28450,Group350.side28450_sound⟩
def t28451 : Card gx false := ⟨Group350.side28451,Group350.side28451_sound⟩
def t28452 : Card gx false := ⟨Group350.side28452,Group350.side28452_sound⟩
def t28453 : Card gx false := ⟨Group350.side28453,Group350.side28453_sound⟩
def t28454 : Card gx false := ⟨Group350.side28454,Group350.side28454_sound⟩
def t28455 : Card gx false := ⟨Group350.side28455,Group350.side28455_sound⟩
def t28456 : Card gx false := ⟨Group350.side28456,Group350.side28456_sound⟩
def t28457 : Card gx false := ⟨Group350.side28457,Group350.side28457_sound⟩
def t28458 : Card gx false := ⟨Group350.side28458,Group350.side28458_sound⟩
def t28459 : Card gx false := ⟨Group350.side28459,Group350.side28459_sound⟩
def t28460 : Card gx false := ⟨Group350.side28460,Group350.side28460_sound⟩
def t28461 : Card gx false := ⟨Group350.side28461,Group350.side28461_sound⟩
def t28462 : Card gx false := ⟨Group350.side28462,Group350.side28462_sound⟩
def t28463 : Card gx false := ⟨Group350.side28463,Group350.side28463_sound⟩
def t28464 : Card gx false := ⟨Group350.side28464,Group350.side28464_sound⟩
def t28465 : Card gx false := ⟨Group350.side28465,Group350.side28465_sound⟩
def t28466 : Card gx false := ⟨Group350.side28466,Group350.side28466_sound⟩
def t28467 : Card gx false := ⟨Group350.side28467,Group350.side28467_sound⟩
def t28468 : Card gx false := ⟨Group350.side28468,Group350.side28468_sound⟩
def t26804 : Card gy true := ⟨Group332.side26804,Group332.side26804_sound⟩
def t28469 : Card gx false := ⟨Group350.side28469,Group350.side28469_sound⟩
def t28470 : Card gx false := ⟨Group350.side28470,Group350.side28470_sound⟩
def t28471 : Card gx false := ⟨Group350.side28471,Group350.side28471_sound⟩
def t28472 : Card gx false := ⟨Group350.side28472,Group350.side28472_sound⟩
def t28473 : Card gx false := ⟨Group350.side28473,Group350.side28473_sound⟩
def t28474 : Card gx false := ⟨Group350.side28474,Group350.side28474_sound⟩
def t28475 : Card gx false := ⟨Group350.side28475,Group350.side28475_sound⟩
def t28476 : Card gx false := ⟨Group350.side28476,Group350.side28476_sound⟩
def t28477 : Card gx false := ⟨Group350.side28477,Group350.side28477_sound⟩
def t28478 : Card gx false := ⟨Group350.side28478,Group350.side28478_sound⟩
def t28479 : Card gx false := ⟨Group350.side28479,Group350.side28479_sound⟩
def t28480 : Card gx false := ⟨Group350.side28480,Group350.side28480_sound⟩
def t28481 : Card gx false := ⟨Group350.side28481,Group350.side28481_sound⟩
def t28482 : Card gx false := ⟨Group350.side28482,Group350.side28482_sound⟩
def t28483 : Card gx false := ⟨Group350.side28483,Group350.side28483_sound⟩
def t28484 : Card gx false := ⟨Group350.side28484,Group350.side28484_sound⟩
def t28485 : Card gx false := ⟨Group350.side28485,Group350.side28485_sound⟩
def t28486 : Card gx false := ⟨Group350.side28486,Group350.side28486_sound⟩
def t28487 : Card gx false := ⟨Group350.side28487,Group350.side28487_sound⟩
def t28488 : Card gx false := ⟨Group350.side28488,Group350.side28488_sound⟩
def t28489 : Card gx false := ⟨Group350.side28489,Group350.side28489_sound⟩
def t28490 : Card gx false := ⟨Group350.side28490,Group350.side28490_sound⟩
def t28491 : Card gx false := ⟨Group350.side28491,Group350.side28491_sound⟩
def t28492 : Card gx false := ⟨Group350.side28492,Group350.side28492_sound⟩
def t28493 : Card gx false := ⟨Group350.side28493,Group350.side28493_sound⟩
def t28494 : Card gx false := ⟨Group350.side28494,Group350.side28494_sound⟩
def t28495 : Card gx false := ⟨Group350.side28495,Group350.side28495_sound⟩
def t28496 : Card gx false := ⟨Group350.side28496,Group350.side28496_sound⟩
def t28497 : Card gx false := ⟨Group350.side28497,Group350.side28497_sound⟩
def t28498 : Card gx false := ⟨Group350.side28498,Group350.side28498_sound⟩
def t28499 : Card gx false := ⟨Group350.side28499,Group350.side28499_sound⟩
def t28500 : Card gx false := ⟨Group350.side28500,Group350.side28500_sound⟩
def t28501 : Card gx false := ⟨Group350.side28501,Group350.side28501_sound⟩
def t28502 : Card gx false := ⟨Group350.side28502,Group350.side28502_sound⟩
def t28503 : Card gx false := ⟨Group350.side28503,Group350.side28503_sound⟩
def t28504 : Card gx false := ⟨Group350.side28504,Group350.side28504_sound⟩
def t28505 : Card gx false := ⟨Group350.side28505,Group350.side28505_sound⟩
def t28506 : Card gx false := ⟨Group350.side28506,Group350.side28506_sound⟩
def t28507 : Card gx false := ⟨Group350.side28507,Group350.side28507_sound⟩
def t28508 : Card gx false := ⟨Group350.side28508,Group350.side28508_sound⟩
def t28509 : Card gx false := ⟨Group350.side28509,Group350.side28509_sound⟩
def t28510 : Card gx false := ⟨Group350.side28510,Group350.side28510_sound⟩
def t28511 : Card gx false := ⟨Group350.side28511,Group350.side28511_sound⟩
def t28512 : Card gx false := ⟨Group350.side28512,Group350.side28512_sound⟩
def t28513 : Card gx false := ⟨Group350.side28513,Group350.side28513_sound⟩
def t28514 : Card gx false := ⟨Group350.side28514,Group350.side28514_sound⟩
def t28515 : Card gx false := ⟨Group350.side28515,Group350.side28515_sound⟩
def t28516 : Card gx false := ⟨Group350.side28516,Group350.side28516_sound⟩
def t28517 : Card gx false := ⟨Group350.side28517,Group350.side28517_sound⟩
def t28518 : Card gx false := ⟨Group350.side28518,Group350.side28518_sound⟩
def t28519 : Card gx false := ⟨Group350.side28519,Group350.side28519_sound⟩
def t28520 : Card gx false := ⟨Group350.side28520,Group350.side28520_sound⟩
def t28521 : Card gx false := ⟨Group350.side28521,Group350.side28521_sound⟩
def t28522 : Card gx false := ⟨Group350.side28522,Group350.side28522_sound⟩
def t28523 : Card gx false := ⟨Group350.side28523,Group350.side28523_sound⟩
def t28524 : Card gx false := ⟨Group350.side28524,Group350.side28524_sound⟩
def t28525 : Card gx false := ⟨Group350.side28525,Group350.side28525_sound⟩
def t28526 : Card gx false := ⟨Group350.side28526,Group350.side28526_sound⟩
def t28527 : Card gx false := ⟨Group350.side28527,Group350.side28527_sound⟩
def t28528 : Card gx false := ⟨Group350.side28528,Group350.side28528_sound⟩
def t28529 : Card gx false := ⟨Group350.side28529,Group350.side28529_sound⟩
def t28530 : Card gx false := ⟨Group351.side28530,Group351.side28530_sound⟩
def t28531 : Card gx false := ⟨Group351.side28531,Group351.side28531_sound⟩
def t28532 : Card gx false := ⟨Group351.side28532,Group351.side28532_sound⟩
def t28533 : Card gx false := ⟨Group351.side28533,Group351.side28533_sound⟩
def t28534 : Card gx false := ⟨Group351.side28534,Group351.side28534_sound⟩
def t28535 : Card gx false := ⟨Group351.side28535,Group351.side28535_sound⟩
def t28536 : Card gx false := ⟨Group351.side28536,Group351.side28536_sound⟩
def t28537 : Card gx false := ⟨Group351.side28537,Group351.side28537_sound⟩
def t28538 : Card gx false := ⟨Group351.side28538,Group351.side28538_sound⟩
def t28539 : Card gx false := ⟨Group351.side28539,Group351.side28539_sound⟩
def t28540 : Card gx false := ⟨Group351.side28540,Group351.side28540_sound⟩
def t28541 : Card gx false := ⟨Group351.side28541,Group351.side28541_sound⟩
def t28542 : Card gx false := ⟨Group351.side28542,Group351.side28542_sound⟩
def t28543 : Card gx false := ⟨Group351.side28543,Group351.side28543_sound⟩
def t28544 : Card gx false := ⟨Group351.side28544,Group351.side28544_sound⟩
def t28545 : Card gx false := ⟨Group351.side28545,Group351.side28545_sound⟩
def t28546 : Card gx false := ⟨Group351.side28546,Group351.side28546_sound⟩
def t28547 : Card gx false := ⟨Group351.side28547,Group351.side28547_sound⟩
def t28548 : Card gx false := ⟨Group351.side28548,Group351.side28548_sound⟩
def t28549 : Card gx false := ⟨Group351.side28549,Group351.side28549_sound⟩
def t28550 : Card gx false := ⟨Group351.side28550,Group351.side28550_sound⟩
def t28551 : Card gx false := ⟨Group351.side28551,Group351.side28551_sound⟩
def t28552 : Card gx false := ⟨Group351.side28552,Group351.side28552_sound⟩
def t28553 : Card gx false := ⟨Group351.side28553,Group351.side28553_sound⟩
def t28554 : Card gx false := ⟨Group351.side28554,Group351.side28554_sound⟩
def t28555 : Card gx false := ⟨Group351.side28555,Group351.side28555_sound⟩
def t28556 : Card gx false := ⟨Group351.side28556,Group351.side28556_sound⟩
def t28557 : Card gx false := ⟨Group351.side28557,Group351.side28557_sound⟩
def t28558 : Card gx false := ⟨Group351.side28558,Group351.side28558_sound⟩
def t28559 : Card gx false := ⟨Group351.side28559,Group351.side28559_sound⟩
def t28560 : Card gx false := ⟨Group351.side28560,Group351.side28560_sound⟩
def t28561 : Card gx false := ⟨Group351.side28561,Group351.side28561_sound⟩
def t28562 : Card gx false := ⟨Group351.side28562,Group351.side28562_sound⟩
def t28563 : Card gx false := ⟨Group351.side28563,Group351.side28563_sound⟩
def t28564 : Card gx false := ⟨Group351.side28564,Group351.side28564_sound⟩
def t28565 : Card gx false := ⟨Group351.side28565,Group351.side28565_sound⟩
def t28566 : Card gx false := ⟨Group351.side28566,Group351.side28566_sound⟩
def t28567 : Card gx false := ⟨Group351.side28567,Group351.side28567_sound⟩
def t28568 : Card gx false := ⟨Group351.side28568,Group351.side28568_sound⟩
def t28569 : Card gx false := ⟨Group351.side28569,Group351.side28569_sound⟩
def t28570 : Card gx false := ⟨Group351.side28570,Group351.side28570_sound⟩
def t28571 : Card gx false := ⟨Group351.side28571,Group351.side28571_sound⟩
def t28572 : Card gx false := ⟨Group351.side28572,Group351.side28572_sound⟩
def t28573 : Card gx false := ⟨Group351.side28573,Group351.side28573_sound⟩
def t28574 : Card gx false := ⟨Group351.side28574,Group351.side28574_sound⟩
def t28575 : Card gx false := ⟨Group351.side28575,Group351.side28575_sound⟩
def t28576 : Card gx false := ⟨Group351.side28576,Group351.side28576_sound⟩
def t28577 : Card gx false := ⟨Group351.side28577,Group351.side28577_sound⟩
def t28578 : Card gx false := ⟨Group351.side28578,Group351.side28578_sound⟩
def t28579 : Card gx false := ⟨Group351.side28579,Group351.side28579_sound⟩
def t28580 : Card gx false := ⟨Group351.side28580,Group351.side28580_sound⟩
def t28581 : Card gx false := ⟨Group351.side28581,Group351.side28581_sound⟩
def t28582 : Card gx false := ⟨Group351.side28582,Group351.side28582_sound⟩
def t28583 : Card gx false := ⟨Group351.side28583,Group351.side28583_sound⟩
def t28584 : Card gx false := ⟨Group351.side28584,Group351.side28584_sound⟩
def t28585 : Card gx false := ⟨Group351.side28585,Group351.side28585_sound⟩
def t28586 : Card gx false := ⟨Group351.side28586,Group351.side28586_sound⟩
def t28587 : Card gx false := ⟨Group351.side28587,Group351.side28587_sound⟩
def t28588 : Card gx false := ⟨Group351.side28588,Group351.side28588_sound⟩
def t28589 : Card gx false := ⟨Group351.side28589,Group351.side28589_sound⟩
def t28590 : Card gx false := ⟨Group351.side28590,Group351.side28590_sound⟩
def t28591 : Card gx false := ⟨Group351.side28591,Group351.side28591_sound⟩
def t28592 : Card gx false := ⟨Group351.side28592,Group351.side28592_sound⟩
def t28593 : Card gx false := ⟨Group351.side28593,Group351.side28593_sound⟩
def t28594 : Card gx false := ⟨Group351.side28594,Group351.side28594_sound⟩
def t28595 : Card gx false := ⟨Group351.side28595,Group351.side28595_sound⟩
def t28596 : Card gx false := ⟨Group351.side28596,Group351.side28596_sound⟩
def t28597 : Card gx false := ⟨Group351.side28597,Group351.side28597_sound⟩
def t28598 : Card gx false := ⟨Group351.side28598,Group351.side28598_sound⟩
def t28599 : Card gx false := ⟨Group351.side28599,Group351.side28599_sound⟩
def t28600 : Card gx false := ⟨Group351.side28600,Group351.side28600_sound⟩
def t28601 : Card gx false := ⟨Group351.side28601,Group351.side28601_sound⟩
def t28602 : Card gx false := ⟨Group351.side28602,Group351.side28602_sound⟩
def t28603 : Card gx false := ⟨Group351.side28603,Group351.side28603_sound⟩
def t28604 : Card gx false := ⟨Group351.side28604,Group351.side28604_sound⟩
def t28605 : Card gx false := ⟨Group351.side28605,Group351.side28605_sound⟩
def t28606 : Card gx false := ⟨Group351.side28606,Group351.side28606_sound⟩
def t28607 : Card gx false := ⟨Group351.side28607,Group351.side28607_sound⟩
def t28608 : Card gx false := ⟨Group351.side28608,Group351.side28608_sound⟩
def t28609 : Card gx false := ⟨Group351.side28609,Group351.side28609_sound⟩
def t28610 : Card gx false := ⟨Group351.side28610,Group351.side28610_sound⟩
def t28611 : Card gx false := ⟨Group351.side28611,Group351.side28611_sound⟩
def t28612 : Card gx false := ⟨Group351.side28612,Group351.side28612_sound⟩
def t28613 : Card gx false := ⟨Group351.side28613,Group351.side28613_sound⟩
def t28614 : Card gx false := ⟨Group351.side28614,Group351.side28614_sound⟩
def t28615 : Card gx false := ⟨Group351.side28615,Group351.side28615_sound⟩
def t28616 : Card gx false := ⟨Group351.side28616,Group351.side28616_sound⟩
def t28617 : Card gx false := ⟨Group351.side28617,Group351.side28617_sound⟩
def t28618 : Card gx false := ⟨Group351.side28618,Group351.side28618_sound⟩
def t28619 : Card gx false := ⟨Group351.side28619,Group351.side28619_sound⟩
def t28620 : Card gx false := ⟨Group351.side28620,Group351.side28620_sound⟩
def t28621 : Card gx false := ⟨Group351.side28621,Group351.side28621_sound⟩
def t28622 : Card gx false := ⟨Group351.side28622,Group351.side28622_sound⟩
def t28623 : Card gx false := ⟨Group351.side28623,Group351.side28623_sound⟩
def t28624 : Card gx false := ⟨Group351.side28624,Group351.side28624_sound⟩
def t28625 : Card gx false := ⟨Group351.side28625,Group351.side28625_sound⟩
def t28626 : Card gx false := ⟨Group351.side28626,Group351.side28626_sound⟩
def t28627 : Card gx false := ⟨Group351.side28627,Group351.side28627_sound⟩
def t28628 : Card gx false := ⟨Group351.side28628,Group351.side28628_sound⟩
def t28629 : Card gx false := ⟨Group351.side28629,Group351.side28629_sound⟩
def t28630 : Card gx false := ⟨Group351.side28630,Group351.side28630_sound⟩
def t28631 : Card gx false := ⟨Group351.side28631,Group351.side28631_sound⟩
def t28632 : Card gx false := ⟨Group351.side28632,Group351.side28632_sound⟩
def t28633 : Card gx false := ⟨Group351.side28633,Group351.side28633_sound⟩
def t28634 : Card gx false := ⟨Group351.side28634,Group351.side28634_sound⟩
def t28635 : Card gx false := ⟨Group351.side28635,Group351.side28635_sound⟩
def t28636 : Card gx false := ⟨Group351.side28636,Group351.side28636_sound⟩
def t28637 : Card gx false := ⟨Group351.side28637,Group351.side28637_sound⟩
def t28638 : Card gx false := ⟨Group351.side28638,Group351.side28638_sound⟩
def t28639 : Card gx false := ⟨Group351.side28639,Group351.side28639_sound⟩
def t28640 : Card gx false := ⟨Group351.side28640,Group351.side28640_sound⟩
def t28641 : Card gx false := ⟨Group351.side28641,Group351.side28641_sound⟩
def t28642 : Card gx false := ⟨Group351.side28642,Group351.side28642_sound⟩
def t28643 : Card gx false := ⟨Group351.side28643,Group351.side28643_sound⟩
def t28644 : Card gx false := ⟨Group351.side28644,Group351.side28644_sound⟩
def t28645 : Card gx false := ⟨Group351.side28645,Group351.side28645_sound⟩
def t28646 : Card gx false := ⟨Group351.side28646,Group351.side28646_sound⟩
def t28647 : Card gx false := ⟨Group351.side28647,Group351.side28647_sound⟩
def t28648 : Card gx false := ⟨Group351.side28648,Group351.side28648_sound⟩
def t28649 : Card gx false := ⟨Group351.side28649,Group351.side28649_sound⟩
def t28650 : Card gx false := ⟨Group351.side28650,Group351.side28650_sound⟩
def t28651 : Card gx false := ⟨Group351.side28651,Group351.side28651_sound⟩
def t28652 : Card gx false := ⟨Group351.side28652,Group351.side28652_sound⟩
def t28653 : Card gx false := ⟨Group351.side28653,Group351.side28653_sound⟩
def t28654 : Card gx false := ⟨Group351.side28654,Group351.side28654_sound⟩
def t28655 : Card gx false := ⟨Group351.side28655,Group351.side28655_sound⟩
def t28656 : Card gx false := ⟨Group351.side28656,Group351.side28656_sound⟩
def t28657 : Card gx false := ⟨Group351.side28657,Group351.side28657_sound⟩
def t28658 : Card gx false := ⟨Group351.side28658,Group351.side28658_sound⟩
def t28659 : Card gx false := ⟨Group351.side28659,Group351.side28659_sound⟩
def t28660 : Card gx false := ⟨Group351.side28660,Group351.side28660_sound⟩
def t28661 : Card gx false := ⟨Group351.side28661,Group351.side28661_sound⟩
def t28662 : Card gx false := ⟨Group351.side28662,Group351.side28662_sound⟩
def t28663 : Card gx false := ⟨Group351.side28663,Group351.side28663_sound⟩
def t28664 : Card gx false := ⟨Group351.side28664,Group351.side28664_sound⟩
def t28665 : Card gx false := ⟨Group351.side28665,Group351.side28665_sound⟩
def t28666 : Card gx false := ⟨Group351.side28666,Group351.side28666_sound⟩
def t28667 : Card gx false := ⟨Group351.side28667,Group351.side28667_sound⟩
def t28668 : Card gx false := ⟨Group351.side28668,Group351.side28668_sound⟩
def t28669 : Card gx false := ⟨Group351.side28669,Group351.side28669_sound⟩
def t28670 : Card gx false := ⟨Group351.side28670,Group351.side28670_sound⟩
def t28671 : Card gx false := ⟨Group351.side28671,Group351.side28671_sound⟩
def t28672 : Card gx false := ⟨Group351.side28672,Group351.side28672_sound⟩
def t28673 : Card gx false := ⟨Group351.side28673,Group351.side28673_sound⟩
def t28674 : Card gx false := ⟨Group351.side28674,Group351.side28674_sound⟩
def t28675 : Card gx false := ⟨Group351.side28675,Group351.side28675_sound⟩
def t28676 : Card gx false := ⟨Group351.side28676,Group351.side28676_sound⟩
def t28677 : Card gx false := ⟨Group351.side28677,Group351.side28677_sound⟩
def t28678 : Card gx false := ⟨Group351.side28678,Group351.side28678_sound⟩
def t28679 : Card gx false := ⟨Group351.side28679,Group351.side28679_sound⟩
def t28680 : Card gx false := ⟨Group351.side28680,Group351.side28680_sound⟩
def t28681 : Card gx false := ⟨Group351.side28681,Group351.side28681_sound⟩
def t28682 : Card gx false := ⟨Group351.side28682,Group351.side28682_sound⟩
def t28683 : Card gx false := ⟨Group351.side28683,Group351.side28683_sound⟩
def t28684 : Card gx false := ⟨Group351.side28684,Group351.side28684_sound⟩
def t28685 : Card gx false := ⟨Group351.side28685,Group351.side28685_sound⟩
def t28686 : Card gx false := ⟨Group351.side28686,Group351.side28686_sound⟩
def t28687 : Card gx false := ⟨Group351.side28687,Group351.side28687_sound⟩
def t28688 : Card gx false := ⟨Group351.side28688,Group351.side28688_sound⟩
def t28689 : Card gx false := ⟨Group351.side28689,Group351.side28689_sound⟩
def t28690 : Card gx false := ⟨Group351.side28690,Group351.side28690_sound⟩
def t28691 : Card gx false := ⟨Group351.side28691,Group351.side28691_sound⟩
def t28692 : Card gx false := ⟨Group351.side28692,Group351.side28692_sound⟩
def t28693 : Card gx false := ⟨Group351.side28693,Group351.side28693_sound⟩
def t28694 : Card gx false := ⟨Group351.side28694,Group351.side28694_sound⟩
def t28695 : Card gx false := ⟨Group351.side28695,Group351.side28695_sound⟩
def t28696 : Card gx false := ⟨Group351.side28696,Group351.side28696_sound⟩
def t28697 : Card gx false := ⟨Group351.side28697,Group351.side28697_sound⟩
def t28698 : Card gx false := ⟨Group351.side28698,Group351.side28698_sound⟩
def t28699 : Card gx false := ⟨Group351.side28699,Group351.side28699_sound⟩
def t28700 : Card gx false := ⟨Group351.side28700,Group351.side28700_sound⟩
def t28701 : Card gx false := ⟨Group351.side28701,Group351.side28701_sound⟩
def t28702 : Card gx false := ⟨Group351.side28702,Group351.side28702_sound⟩
def t28703 : Card gx false := ⟨Group351.side28703,Group351.side28703_sound⟩
def t28704 : Card gx false := ⟨Group351.side28704,Group351.side28704_sound⟩
def t28705 : Card gx false := ⟨Group351.side28705,Group351.side28705_sound⟩
def t28706 : Card gx false := ⟨Group351.side28706,Group351.side28706_sound⟩
def t28707 : Card gx false := ⟨Group351.side28707,Group351.side28707_sound⟩
def t28708 : Card gx false := ⟨Group351.side28708,Group351.side28708_sound⟩
def t28709 : Card gx false := ⟨Group351.side28709,Group351.side28709_sound⟩
def t28710 : Card gx false := ⟨Group351.side28710,Group351.side28710_sound⟩
def t28711 : Card gx false := ⟨Group351.side28711,Group351.side28711_sound⟩
def t28712 : Card gx false := ⟨Group351.side28712,Group351.side28712_sound⟩
def t28713 : Card gx false := ⟨Group351.side28713,Group351.side28713_sound⟩
def t28714 : Card gx false := ⟨Group351.side28714,Group351.side28714_sound⟩
def t28715 : Card gx false := ⟨Group351.side28715,Group351.side28715_sound⟩
def t28716 : Card gx false := ⟨Group351.side28716,Group351.side28716_sound⟩
def t28717 : Card gx false := ⟨Group351.side28717,Group351.side28717_sound⟩
def t28718 : Card gx false := ⟨Group351.side28718,Group351.side28718_sound⟩
def t28719 : Card gx false := ⟨Group351.side28719,Group351.side28719_sound⟩
def t28720 : Card gx false := ⟨Group351.side28720,Group351.side28720_sound⟩
def t28721 : Card gx false := ⟨Group351.side28721,Group351.side28721_sound⟩
def t28722 : Card gx false := ⟨Group351.side28722,Group351.side28722_sound⟩
def t28723 : Card gx false := ⟨Group351.side28723,Group351.side28723_sound⟩
def t28724 : Card gx false := ⟨Group351.side28724,Group351.side28724_sound⟩
def t28725 : Card gx false := ⟨Group351.side28725,Group351.side28725_sound⟩
def t28726 : Card gx false := ⟨Group351.side28726,Group351.side28726_sound⟩
def t28727 : Card gx false := ⟨Group351.side28727,Group351.side28727_sound⟩
def t28728 : Card gx false := ⟨Group351.side28728,Group351.side28728_sound⟩
def t28729 : Card gx false := ⟨Group351.side28729,Group351.side28729_sound⟩
def t28730 : Card gx false := ⟨Group351.side28730,Group351.side28730_sound⟩
def t28731 : Card gx false := ⟨Group351.side28731,Group351.side28731_sound⟩
def t28732 : Card gx false := ⟨Group351.side28732,Group351.side28732_sound⟩
def t28733 : Card gx false := ⟨Group351.side28733,Group351.side28733_sound⟩
def t28734 : Card gx false := ⟨Group351.side28734,Group351.side28734_sound⟩
def t28735 : Card gx false := ⟨Group351.side28735,Group351.side28735_sound⟩
def t28736 : Card gx false := ⟨Group351.side28736,Group351.side28736_sound⟩
def t28737 : Card gx false := ⟨Group351.side28737,Group351.side28737_sound⟩
def t28738 : Card gx false := ⟨Group351.side28738,Group351.side28738_sound⟩
def t28739 : Card gx false := ⟨Group351.side28739,Group351.side28739_sound⟩
def t28740 : Card gx false := ⟨Group351.side28740,Group351.side28740_sound⟩
def t28741 : Card gx false := ⟨Group351.side28741,Group351.side28741_sound⟩
def t28742 : Card gx false := ⟨Group351.side28742,Group351.side28742_sound⟩
def t28743 : Card gx false := ⟨Group351.side28743,Group351.side28743_sound⟩
def t28744 : Card gx false := ⟨Group351.side28744,Group351.side28744_sound⟩
def t28745 : Card gx false := ⟨Group351.side28745,Group351.side28745_sound⟩
def t28746 : Card gx false := ⟨Group351.side28746,Group351.side28746_sound⟩
def t28747 : Card gx false := ⟨Group351.side28747,Group351.side28747_sound⟩
def t28748 : Card gx false := ⟨Group351.side28748,Group351.side28748_sound⟩
def t28749 : Card gx false := ⟨Group351.side28749,Group351.side28749_sound⟩
def t28750 : Card gx false := ⟨Group351.side28750,Group351.side28750_sound⟩
def t28751 : Card gx false := ⟨Group351.side28751,Group351.side28751_sound⟩
def t28752 : Card gx false := ⟨Group351.side28752,Group351.side28752_sound⟩
def t28753 : Card gx false := ⟨Group351.side28753,Group351.side28753_sound⟩
def t28754 : Card gx false := ⟨Group351.side28754,Group351.side28754_sound⟩
def t28755 : Card gx false := ⟨Group351.side28755,Group351.side28755_sound⟩
def t28756 : Card gx false := ⟨Group351.side28756,Group351.side28756_sound⟩
def t28757 : Card gx false := ⟨Group351.side28757,Group351.side28757_sound⟩
def t28758 : Card gx false := ⟨Group351.side28758,Group351.side28758_sound⟩
def t28759 : Card gx false := ⟨Group351.side28759,Group351.side28759_sound⟩
def t28760 : Card gx false := ⟨Group351.side28760,Group351.side28760_sound⟩
def t27334 : Card gy true := ⟨Group338.side27334,Group338.side27334_sound⟩
def t27335 : Card gy true := ⟨Group338.side27335,Group338.side27335_sound⟩
def t28761 : Card gx false := ⟨Group351.side28761,Group351.side28761_sound⟩
def t27383 : Card gy true := ⟨Group338.side27383,Group338.side27383_sound⟩
def t27384 : Card gy true := ⟨Group338.side27384,Group338.side27384_sound⟩
def t28762 : Card gx false := ⟨Group351.side28762,Group351.side28762_sound⟩
def t28763 : Card gx false := ⟨Group351.side28763,Group351.side28763_sound⟩
def t28764 : Card gy true := ⟨Group351.side28764,Group351.side28764_sound⟩
def t28765 : Card gy true := ⟨Group351.side28765,Group351.side28765_sound⟩
def t28766 : Card gx false := ⟨Group351.side28766,Group351.side28766_sound⟩
def t28767 : Card gx false := ⟨Group351.side28767,Group351.side28767_sound⟩
def t28768 : Card gx false := ⟨Group351.side28768,Group351.side28768_sound⟩
def t28769 : Card gx false := ⟨Group351.side28769,Group351.side28769_sound⟩
def t28770 : Card gx false := ⟨Group351.side28770,Group351.side28770_sound⟩
def t28771 : Card gx false := ⟨Group351.side28771,Group351.side28771_sound⟩
def t28772 : Card gx false := ⟨Group351.side28772,Group351.side28772_sound⟩
def t28773 : Card gx false := ⟨Group351.side28773,Group351.side28773_sound⟩
def t28774 : Card gx false := ⟨Group351.side28774,Group351.side28774_sound⟩
def t28775 : Card gx false := ⟨Group351.side28775,Group351.side28775_sound⟩
def t28776 : Card gx false := ⟨Group352.side28776,Group352.side28776_sound⟩
def t28777 : Card gx false := ⟨Group352.side28777,Group352.side28777_sound⟩
def t28778 : Card gx false := ⟨Group352.side28778,Group352.side28778_sound⟩
def t28779 : Card gx false := ⟨Group352.side28779,Group352.side28779_sound⟩
def t28780 : Card gx false := ⟨Group352.side28780,Group352.side28780_sound⟩
def t28781 : Card gx false := ⟨Group352.side28781,Group352.side28781_sound⟩
def t28782 : Card gx false := ⟨Group352.side28782,Group352.side28782_sound⟩
def t28783 : Card gx false := ⟨Group352.side28783,Group352.side28783_sound⟩
def t26711 : Card gy true := ⟨Group331.side26711,Group331.side26711_sound⟩
def t28784 : Card gx false := ⟨Group352.side28784,Group352.side28784_sound⟩
def t28785 : Card gx false := ⟨Group352.side28785,Group352.side28785_sound⟩
def t28786 : Card gx false := ⟨Group352.side28786,Group352.side28786_sound⟩
def t28787 : Card gx false := ⟨Group352.side28787,Group352.side28787_sound⟩
def t28788 : Card gx false := ⟨Group352.side28788,Group352.side28788_sound⟩
def t28789 : Card gx false := ⟨Group352.side28789,Group352.side28789_sound⟩
def t27312 : Card gy true := ⟨Group337.side27312,Group337.side27312_sound⟩
def t28790 : Card gx false := ⟨Group352.side28790,Group352.side28790_sound⟩
def t28791 : Card gx false := ⟨Group352.side28791,Group352.side28791_sound⟩
def t28792 : Card gx false := ⟨Group352.side28792,Group352.side28792_sound⟩
def t27322 : Card gy true := ⟨Group337.side27322,Group337.side27322_sound⟩
def t28793 : Card gx false := ⟨Group352.side28793,Group352.side28793_sound⟩
def t28794 : Card gx false := ⟨Group352.side28794,Group352.side28794_sound⟩
def t28795 : Card gx false := ⟨Group352.side28795,Group352.side28795_sound⟩
def t28796 : Card gx false := ⟨Group352.side28796,Group352.side28796_sound⟩
def t28797 : Card gx false := ⟨Group352.side28797,Group352.side28797_sound⟩
def t28798 : Card gx false := ⟨Group352.side28798,Group352.side28798_sound⟩
def t28799 : Card gx false := ⟨Group352.side28799,Group352.side28799_sound⟩
def t28800 : Card gx false := ⟨Group352.side28800,Group352.side28800_sound⟩
def t28801 : Card gx false := ⟨Group352.side28801,Group352.side28801_sound⟩
def t28802 : Card gx false := ⟨Group352.side28802,Group352.side28802_sound⟩
def t28803 : Card gx false := ⟨Group352.side28803,Group352.side28803_sound⟩
def t28804 : Card gx false := ⟨Group352.side28804,Group352.side28804_sound⟩
def t28805 : Card gx false := ⟨Group352.side28805,Group352.side28805_sound⟩
def t28806 : Card gx false := ⟨Group352.side28806,Group352.side28806_sound⟩
def t28807 : Card gx false := ⟨Group352.side28807,Group352.side28807_sound⟩
def t28808 : Card gx false := ⟨Group352.side28808,Group352.side28808_sound⟩
def t28809 : Card gx false := ⟨Group352.side28809,Group352.side28809_sound⟩
def t28810 : Card gx false := ⟨Group352.side28810,Group352.side28810_sound⟩
def t28811 : Card gx false := ⟨Group352.side28811,Group352.side28811_sound⟩
def t28812 : Card gx false := ⟨Group352.side28812,Group352.side28812_sound⟩
def t28813 : Card gx false := ⟨Group352.side28813,Group352.side28813_sound⟩
def t28814 : Card gx false := ⟨Group352.side28814,Group352.side28814_sound⟩
def t28815 : Card gx false := ⟨Group352.side28815,Group352.side28815_sound⟩
def t28816 : Card gx false := ⟨Group352.side28816,Group352.side28816_sound⟩
def t28817 : Card gx false := ⟨Group352.side28817,Group352.side28817_sound⟩
def t28818 : Card gx false := ⟨Group352.side28818,Group352.side28818_sound⟩
def t28819 : Card gx false := ⟨Group352.side28819,Group352.side28819_sound⟩
def t28820 : Card gx false := ⟨Group352.side28820,Group352.side28820_sound⟩
def t28821 : Card gx false := ⟨Group352.side28821,Group352.side28821_sound⟩
def t28822 : Card gx false := ⟨Group352.side28822,Group352.side28822_sound⟩
def t28823 : Card gx false := ⟨Group352.side28823,Group352.side28823_sound⟩
def t28824 : Card gx false := ⟨Group352.side28824,Group352.side28824_sound⟩
def t28825 : Card gx false := ⟨Group352.side28825,Group352.side28825_sound⟩
def t28826 : Card gx false := ⟨Group352.side28826,Group352.side28826_sound⟩
def t28827 : Card gx false := ⟨Group352.side28827,Group352.side28827_sound⟩
def t28828 : Card gx false := ⟨Group352.side28828,Group352.side28828_sound⟩
def t28829 : Card gx false := ⟨Group352.side28829,Group352.side28829_sound⟩
def t28830 : Card gx false := ⟨Group352.side28830,Group352.side28830_sound⟩
def t28831 : Card gx false := ⟨Group352.side28831,Group352.side28831_sound⟩
def t28832 : Card gx false := ⟨Group352.side28832,Group352.side28832_sound⟩
def t28833 : Card gx false := ⟨Group352.side28833,Group352.side28833_sound⟩
def t28834 : Card gx false := ⟨Group352.side28834,Group352.side28834_sound⟩
def t28835 : Card gx false := ⟨Group352.side28835,Group352.side28835_sound⟩
def t28836 : Card gx false := ⟨Group352.side28836,Group352.side28836_sound⟩
def t28837 : Card gx false := ⟨Group352.side28837,Group352.side28837_sound⟩
def t28838 : Card gx false := ⟨Group352.side28838,Group352.side28838_sound⟩
def t28839 : Card gx false := ⟨Group352.side28839,Group352.side28839_sound⟩
def t28840 : Card gx false := ⟨Group352.side28840,Group352.side28840_sound⟩
def t28841 : Card gx false := ⟨Group352.side28841,Group352.side28841_sound⟩
def t28842 : Card gx false := ⟨Group352.side28842,Group352.side28842_sound⟩
def t28843 : Card gx false := ⟨Group352.side28843,Group352.side28843_sound⟩
def t28844 : Card gx false := ⟨Group352.side28844,Group352.side28844_sound⟩
def t28845 : Card gx false := ⟨Group352.side28845,Group352.side28845_sound⟩
def t28846 : Card gx false := ⟨Group352.side28846,Group352.side28846_sound⟩
def t28847 : Card gx false := ⟨Group352.side28847,Group352.side28847_sound⟩
def t28848 : Card gx false := ⟨Group352.side28848,Group352.side28848_sound⟩
def t28849 : Card gx false := ⟨Group352.side28849,Group352.side28849_sound⟩
def t28850 : Card gx false := ⟨Group352.side28850,Group352.side28850_sound⟩
def t28851 : Card gx false := ⟨Group352.side28851,Group352.side28851_sound⟩
def t28852 : Card gx false := ⟨Group352.side28852,Group352.side28852_sound⟩
def t28853 : Card gx false := ⟨Group352.side28853,Group352.side28853_sound⟩
def t28854 : Card gx false := ⟨Group352.side28854,Group352.side28854_sound⟩
def t28855 : Card gx false := ⟨Group352.side28855,Group352.side28855_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.stop 63 t28161 t26729)
(.right false 206250000000000000000000000
(.stop 31 t28162 t26672)
(.stop 47 t28162 t26673)))
(.right false 618750000000000000000000000
(.left false 250000000000000000000000000
(.right true 213750000000000000000000000
(.stop 47 t28161 t26679)
(.stop 63 t28161 t26678))
(.left false 375000000000000000000000000
(.right true 213750000000000000000000000
(.stop 47 t28163 t26679)
(.stop 63 t28163 t26678))
(.right true 213750000000000000000000000
(.stop 47 t28164 t26679)
(.right false 515625000000000000000000000
(.stop 47 t28164 t26692)
(.stop 63 t28164 t26693)))))
(.left false 250000000000000000000000000
(.right true 213750000000000000000000000
(.stop 47 t28161 t26681)
(.left false 125000000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28165 t26784)
(.stop 95 t28165 t26785))
(.right false 721875000000000000000000000
(.stop 63 t28166 t26784)
(.left false 187500000000000000000000000
(.stop 95 t28167 t26785)
(.left true 213750000000000000000000000
(.stop 95 t28169 t26785)
(.stop 63 t28168 t26785))))))
(.left false 375000000000000000000000000
(.right true 213750000000000000000000000
(.stop 47 t28163 t26681)
(.left true 213750000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28172 t26784)
(.left true 124687500000000000000000000
(.stop 95 t28174 t26785)
(.stop 95 t28173 t26785)))
(.left false 312500000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28170 t26784)
(.stop 95 t28170 t26785))
(.right false 721875000000000000000000000
(.stop 63 t28171 t26784)
(.stop 95 t28171 t26785)))))
(.right true 213750000000000000000000000
(.stop 63 t28164 t26681)
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28179 t26784)
(.stop 95 t28179 t26785))
(.right false 721875000000000000000000000
(.stop 63 t28178 t26784)
(.stop 95 t28178 t26785)))
(.right false 721875000000000000000000000
(.stop 63 t28175 t26784)
(.right true 267187500000000000000000000
(.stop 95 t28175 t26872)
(.left false 437500000000000000000000000
(.stop 95 t28176 t26871)
(.stop 95 t28177 t26871))))))))))
(.right false 412500000000000000000000000
(.left false 750000000000000000000000000
(.right false 206250000000000000000000000
(.stop 31 t28180 t26672)
(.right false 309375000000000000000000000
(.stop 47 t28180 t26685)
(.stop 47 t28180 t26687)))
(.right false 206250000000000000000000000
(.stop 47 t28181 t26672)
(.right false 309375000000000000000000000
(.stop 47 t28181 t26685)
(.stop 63 t28181 t26687))))
(.left false 750000000000000000000000000
(.right false 618750000000000000000000000
(.right true 213750000000000000000000000
(.left true 213750000000000000000000000
(.stop 47 t28185 t26679)
(.stop 47 t28182 t26679))
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 47 t28185 t26692)
(.stop 95 t28185 t26693))
(.right false 515625000000000000000000000
(.stop 47 t28182 t26692)
(.left false 625000000000000000000000000
(.stop 63 t28183 t26693)
(.stop 63 t28184 t26693)))))
(.right true 213750000000000000000000000
(.left true 213750000000000000000000000
(.stop 95 t28185 t26681)
(.stop 95 t28182 t26681))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28192 t26784)
(.left false 625000000000000000000000000
(.stop 95 t28193 t26785)
(.stop 95 t28194 t26785)))
(.left false 625000000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28190 t26784)
(.stop 95 t28190 t26785))
(.right false 721875000000000000000000000
(.stop 63 t28191 t26784)
(.stop 95 t28191 t26785))))
(.left false 625000000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t28183 t26784)
(.right true 267187500000000000000000000
(.stop 95 t28183 t26872)
(.left true 267187500000000000000000000
(.stop 127 t28187 t26871)
(.stop 127 t28186 t26871))))
(.right true 267187500000000000000000000
(.stop 127 t28184 t26701)
(.right false 721875000000000000000000000
(.stop 95 t28184 t26875)
(.left true 267187500000000000000000000
(.stop 127 t28189 t26871)
(.stop 127 t28188 t26871))))))))
(.right false 618750000000000000000000000
(.right true 213750000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t28198 t26679)
(.stop 47 t28195 t26679))
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t28198 t26692)
(.stop 95 t28198 t26693))
(.right false 515625000000000000000000000
(.stop 63 t28195 t26692)
(.left false 875000000000000000000000000
(.stop 63 t28196 t26693)
(.stop 63 t28197 t26693)))))
(.right true 213750000000000000000000000
(.left true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 47 t28198 t26771)
(.stop 63 t28198 t26770))
(.stop 95 t28195 t26681))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28207 t26784)
(.left false 875000000000000000000000000
(.stop 95 t28208 t26785)
(.stop 95 t28209 t26785)))
(.left false 875000000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t28205 t26784)
(.stop 95 t28205 t26785))
(.right false 721875000000000000000000000
(.stop 95 t28206 t26784)
(.stop 127 t28206 t26785))))
(.right true 267187500000000000000000000
(.left false 875000000000000000000000000
(.stop 127 t28196 t26701)
(.right false 721875000000000000000000000
(.stop 95 t28197 t26876)
(.stop 95 t28197 t26872)))
(.left true 267187500000000000000000000
(.left false 875000000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t28203 t26875)
(.stop 127 t28203 t26871))
(.right false 721875000000000000000000000
(.stop 95 t28204 t26875)
(.stop 127 t28204 t26871)))
(.left false 875000000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t28199 t26875)
(.stop 127 t28199 t26871))
(.right false 721875000000000000000000000
(.stop 95 t28200 t26875)
(.right true 280546875000000000000000000
(.stop 127 t28200 t28202)
(.stop 159 t28200 t28201))))))))))))

theorem tree11_ok : Route.test 92 359 51993542796367 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.right false 206250000000000000000000000
(.stop 31 t28161 t26704)
(.stop 47 t28161 t26705))
(.right false 206250000000000000000000000
(.stop 31 t28162 t26704)
(.stop 47 t28162 t26705)))
(.right false 618750000000000000000000000
(.left false 250000000000000000000000000
(.stop 95 t28161 t27315)
(.left false 375000000000000000000000000
(.stop 95 t28163 t27315)
(.right false 515625000000000000000000000
(.stop 47 t28164 t26708)
(.stop 63 t28164 t26709))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28165 t26715)
(.stop 95 t28165 t26716))
(.right false 721875000000000000000000000
(.stop 63 t28166 t26715)
(.left false 187500000000000000000000000
(.stop 95 t28167 t26716)
(.stop 127 t28210 t26716))))
(.left false 375000000000000000000000000
(.left true 213750000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28172 t26715)
(.left true 124687500000000000000000000
(.stop 95 t28174 t26716)
(.stop 95 t28173 t26716)))
(.right false 721875000000000000000000000
(.stop 63 t28211 t26715)
(.left false 312500000000000000000000000
(.stop 95 t28170 t26716)
(.stop 95 t28171 t26716))))
(.left true 213750000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28212 t26715)
(.left true 124687500000000000000000000
(.stop 95 t28179 t26716)
(.stop 95 t28178 t26716)))
(.right false 721875000000000000000000000
(.stop 63 t28175 t26715)
(.left false 437500000000000000000000000
(.stop 95 t28176 t26716)
(.stop 95 t28177 t26716))))))))
(.right false 412500000000000000000000000
(.left false 750000000000000000000000000
(.right false 206250000000000000000000000
(.stop 31 t28180 t26704)
(.right false 309375000000000000000000000
(.stop 47 t28180 t26706)
(.stop 47 t28180 t26707)))
(.right false 206250000000000000000000000
(.stop 47 t28181 t26704)
(.right false 309375000000000000000000000
(.stop 47 t28181 t26706)
(.stop 47 t28181 t26707))))
(.left false 750000000000000000000000000
(.right false 618750000000000000000000000
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 47 t28185 t26708)
(.stop 95 t28185 t26709))
(.right false 515625000000000000000000000
(.stop 47 t28182 t26708)
(.stop 95 t28182 t26709)))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28192 t26715)
(.left false 625000000000000000000000000
(.stop 95 t28193 t26716)
(.stop 95 t28194 t26716)))
(.left false 625000000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28190 t26715)
(.stop 95 t28190 t26716))
(.right false 721875000000000000000000000
(.stop 63 t28191 t26715)
(.stop 95 t28191 t26716))))
(.left false 625000000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t28183 t26715)
(.left true 267187500000000000000000000
(.stop 127 t28187 t26716)
(.stop 127 t28186 t26716)))
(.right false 721875000000000000000000000
(.stop 95 t28184 t26715)
(.left true 267187500000000000000000000
(.stop 127 t28189 t26716)
(.stop 127 t28188 t26716))))))
(.right false 618750000000000000000000000
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t28198 t26708)
(.stop 95 t28198 t26709))
(.right false 515625000000000000000000000
(.stop 63 t28195 t26708)
(.stop 95 t28195 t26709)))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28207 t26715)
(.left false 875000000000000000000000000
(.stop 95 t28208 t26716)
(.stop 95 t28209 t26716)))
(.right false 721875000000000000000000000
(.stop 95 t28213 t26715)
(.left false 875000000000000000000000000
(.stop 95 t28205 t26716)
(.stop 95 t28206 t26716))))
(.right false 721875000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t28196 t26715)
(.stop 95 t28197 t26715))
(.left true 267187500000000000000000000
(.left false 875000000000000000000000000
(.stop 127 t28203 t26716)
(.stop 127 t28204 t26716))
(.left false 875000000000000000000000000
(.stop 159 t28199 t26716)
(.stop 159 t28200 t26716)))))))))

theorem tree10_ok : Route.test 92 359 51993542796367 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1463750000000000000000000000
(.left false 250000000000000000000000000
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t28214 t26672)
(.left false 125000000000000000000000000
(.stop 47 t28215 t26673)
(.stop 47 t28216 t26673)))
(.left true 948046875000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t28217 t26672)
(.left false 125000000000000000000000000
(.stop 47 t28218 t26673)
(.stop 47 t28219 t26673)))
(.left false 125000000000000000000000000
(.right false 206250000000000000000000000
(.stop 31 t28220 t26672)
(.stop 47 t28220 t26673))
(.left true 1187480468750000000000000000
(.stop 47 t28221 t26729)
(.stop 31 t28222 t26729)))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t28223 t26677)
(.right false 515625000000000000000000000
(.stop 47 t28224 t26773)
(.stop 63 t28224 t26774)))
(.left true 358671875000000000000000000
(.stop 63 t28225 t26677)
(.right true 213750000000000000000000000
(.stop 47 t28226 t26679)
(.stop 63 t28226 t26678))))
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 47 t28223 t26681)
(.right false 721875000000000000000000000
(.stop 63 t28223 t26784)
(.left false 62500000000000000000000000
(.stop 95 t28227 t26785)
(.stop 63 t28228 t26785))))
(.right true 213750000000000000000000000
(.stop 63 t28224 t26681)
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28229 t26784)
(.left false 62500000000000000000000000
(.stop 95 t28230 t26785)
(.stop 63 t28231 t26785)))
(.right false 721875000000000000000000000
(.stop 63 t28232 t26784)
(.left false 62500000000000000000000000
(.left true 510620117187500000000000000
(.stop 63 t28233 t26785)
(.right false 773437500000000000000000000
(.stop 47 t28234 t28235)
(.stop 63 t28234 t28236)))
(.left true 510620117187500000000000000
(.stop 63 t28237 t26785)
(.stop 63 t28238 t26785)))))))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 47 t28225 t26681)
(.left false 187500000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28239 t26784)
(.stop 63 t28239 t26785))
(.right false 721875000000000000000000000
(.stop 63 t28240 t26784)
(.stop 63 t28240 t26785))))
(.right true 213750000000000000000000000
(.stop 63 t28226 t26681)
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28241 t26784)
(.left false 187500000000000000000000000
(.stop 63 t28242 t26785)
(.stop 63 t28243 t26785)))
(.left false 187500000000000000000000000
(.right false 721875000000000000000000000
(.stop 47 t28244 t26784)
(.stop 63 t28244 t26785))
(.right false 721875000000000000000000000
(.stop 47 t28245 t26784)
(.stop 63 t28245 t26785))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.left true 745449218750000000000000000
(.stop 47 t28246 t26677)
(.stop 47 t28247 t26677))
(.left true 745449218750000000000000000
(.stop 47 t28248 t26677)
(.stop 47 t28249 t26677)))
(.left false 125000000000000000000000000
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.stop 47 t28246 t26681)
(.right false 721875000000000000000000000
(.stop 47 t28246 t26784)
(.left false 62500000000000000000000000
(.left true 657963867187500000000000000
(.right false 773437500000000000000000000
(.stop 47 t28250 t28235)
(.left false 31250000000000000000000000
(.stop 95 t28251 t28236)
(.stop 63 t28252 t28236)))
(.right false 773437500000000000000000000
(.stop 47 t28253 t28235)
(.left false 31250000000000000000000000
(.left true 700555419921875000000000000
(.stop 63 t28254 t28236)
(.right true 267187500000000000000000000
(.stop 47 t28255 t27093)
(.stop 63 t28255 t26912)))
(.left true 700555419921875000000000000
(.stop 63 t28256 t28236)
(.stop 63 t28257 t28236)))))
(.left true 657963867187500000000000000
(.right false 773437500000000000000000000
(.stop 47 t28258 t28235)
(.stop 63 t28258 t28236))
(.left false 93750000000000000000000000
(.right false 773437500000000000000000000
(.stop 47 t28259 t28235)
(.stop 63 t28259 t28236))
(.stop 63 t28260 t26785))))))
(.right false 721875000000000000000000000
(.left false 62500000000000000000000000
(.stop 47 t28261 t26781)
(.stop 47 t28262 t26781))
(.left false 62500000000000000000000000
(.right true 213750000000000000000000000
(.stop 47 t28261 t26924)
(.left true 842143554687500000000000000
(.right false 773437500000000000000000000
(.stop 47 t28263 t28235)
(.left false 31250000000000000000000000
(.left true 792645263671875000000000000
(.right true 267187500000000000000000000
(.stop 47 t28266 t27093)
(.left false 15625000000000000000000000
(.stop 95 t28264 t26912)
(.stop 63 t28265 t26912)))
(.right true 267187500000000000000000000
(.stop 47 t28270 t27093)
(.left false 15625000000000000000000000
(.left true 817106628417968750000000000
(.stop 63 t28267 t26912)
(.stop 63 t28268 t26912))
(.stop 63 t28269 t26912))))
(.left true 792645263671875000000000000
(.stop 63 t28271 t28236)
(.right true 267187500000000000000000000
(.stop 47 t28272 t27093)
(.stop 63 t28272 t26912)))))
(.left false 31250000000000000000000000
(.right false 773437500000000000000000000
(.stop 47 t28273 t28235)
(.left true 893944091796875000000000000
(.right true 267187500000000000000000000
(.stop 47 t28277 t27093)
(.left false 15625000000000000000000000
(.left true 867756042480468750000000000
(.stop 95 t28274 t26912)
(.stop 63 t28275 t26912))
(.stop 63 t28276 t26912)))
(.right true 267187500000000000000000000
(.stop 47 t28282 t27093)
(.left true 920707702636718750000000000
(.left false 15625000000000000000000000
(.stop 63 t28278 t26912)
(.stop 63 t28279 t26912))
(.left false 15625000000000000000000000
(.stop 63 t28280 t26912)
(.stop 63 t28281 t26912))))))
(.right false 773437500000000000000000000
(.stop 47 t28283 t28235)
(.left true 893944091796875000000000000
(.right true 267187500000000000000000000
(.stop 47 t28284 t27093)
(.stop 63 t28284 t26912))
(.right true 267187500000000000000000000
(.stop 47 t28285 t27093)
(.stop 63 t28285 t26912)))))))
(.right true 213750000000000000000000000
(.stop 47 t28262 t26924)
(.left true 842143554687500000000000000
(.left false 93750000000000000000000000
(.right false 773437500000000000000000000
(.stop 47 t28286 t28235)
(.left true 792645263671875000000000000
(.stop 63 t28287 t28236)
(.stop 63 t28288 t28236)))
(.right false 773437500000000000000000000
(.stop 47 t28289 t28235)
(.stop 63 t28289 t28236)))
(.left false 93750000000000000000000000
(.right false 773437500000000000000000000
(.stop 47 t28290 t28235)
(.left true 893944091796875000000000000
(.stop 63 t28291 t28236)
(.stop 63 t28292 t28236)))
(.right false 773437500000000000000000000
(.stop 47 t28293 t28235)
(.left true 893944091796875000000000000
(.stop 63 t28294 t28236)
(.stop 47 t28295 t28236)))))))))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.stop 47 t28248 t26681)
(.left false 187500000000000000000000000
(.right false 721875000000000000000000000
(.stop 47 t28296 t26784)
(.left true 657963867187500000000000000
(.stop 63 t28297 t26785)
(.stop 63 t28298 t26785)))
(.right false 721875000000000000000000000
(.stop 47 t28299 t26784)
(.left true 657963867187500000000000000
(.stop 63 t28300 t26785)
(.stop 63 t28301 t26785)))))
(.left false 187500000000000000000000000
(.right false 721875000000000000000000000
(.stop 47 t28302 t26781)
(.right true 213750000000000000000000000
(.stop 47 t28302 t26924)
(.left true 842143554687500000000000000
(.left false 156250000000000000000000000
(.stop 63 t28303 t26785)
(.stop 63 t28304 t26785))
(.left false 156250000000000000000000000
(.right false 773437500000000000000000000
(.stop 47 t28305 t28235)
(.stop 63 t28305 t28236))
(.stop 63 t28306 t26785)))))
(.right false 721875000000000000000000000
(.stop 47 t28307 t26781)
(.right true 213750000000000000000000000
(.stop 47 t28307 t26924)
(.left true 842143554687500000000000000
(.stop 63 t28308 t26785)
(.stop 63 t28309 t26785))))))))
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t28310 t26677)
(.stop 47 t28311 t26677))
(.left true 1187480468750000000000000000
(.stop 47 t28221 t26677)
(.stop 47 t28222 t26677)))
(.left false 125000000000000000000000000
(.left true 1187480468750000000000000000
(.right false 721875000000000000000000000
(.left false 62500000000000000000000000
(.stop 47 t28312 t26781)
(.stop 47 t28313 t26781))
(.left false 62500000000000000000000000
(.left true 1063159179687500000000000000
(.right true 213750000000000000000000000
(.stop 47 t28322 t26924)
(.left false 31250000000000000000000000
(.left true 1004451904296875000000000000
(.right false 773437500000000000000000000
(.stop 47 t28314 t28235)
(.right true 267187500000000000000000000
(.stop 47 t28314 t27093)
(.left true 975961608886718750000000000
(.stop 63 t28315 t26912)
(.stop 63 t28316 t26912))))
(.right false 773437500000000000000000000
(.stop 47 t28317 t28235)
(.stop 63 t28317 t28236)))
(.left true 1004451904296875000000000000
(.right false 773437500000000000000000000
(.stop 47 t28318 t28235)
(.left true 975961608886718750000000000
(.stop 63 t28319 t28236)
(.stop 63 t28320 t28236)))
(.right false 773437500000000000000000000
(.stop 47 t28321 t28235)
(.stop 63 t28321 t28236)))))
(.right true 213750000000000000000000000
(.stop 47 t28326 t26924)
(.left true 1124168701171875000000000000
(.left false 31250000000000000000000000
(.stop 63 t28323 t26785)
(.stop 63 t28324 t26785))
(.stop 63 t28325 t26785))))
(.left true 1063159179687500000000000000
(.right true 213750000000000000000000000
(.stop 47 t28331 t26924)
(.left false 93750000000000000000000000
(.left true 1004451904296875000000000000
(.right false 773437500000000000000000000
(.stop 47 t28327 t28235)
(.stop 63 t28327 t28236))
(.right false 773437500000000000000000000
(.stop 47 t28328 t28235)
(.stop 47 t28328 t28236)))
(.left true 1004451904296875000000000000
(.right false 773437500000000000000000000
(.stop 47 t28329 t28235)
(.stop 47 t28329 t28236))
(.stop 63 t28330 t26785))))
(.right true 213750000000000000000000000
(.stop 31 t28336 t26924)
(.left false 93750000000000000000000000
(.left true 1124168701171875000000000000
(.stop 47 t28332 t26785)
(.stop 47 t28333 t26785))
(.left true 1124168701171875000000000000
(.stop 47 t28334 t26785)
(.stop 47 t28335 t26785)))))))
(.left false 62500000000000000000000000
(.right false 721875000000000000000000000
(.stop 47 t28337 t26781)
(.left true 1321010742187500000000000000
(.right true 213750000000000000000000000
(.stop 31 t28338 t26924)
(.stop 47 t28338 t26785))
(.stop 47 t28339 t26782)))
(.right false 721875000000000000000000000
(.stop 47 t28340 t26781)
(.left true 1321010742187500000000000000
(.right true 213750000000000000000000000
(.stop 31 t28341 t26924)
(.stop 47 t28341 t26785))
(.stop 47 t28342 t26782)))))
(.left true 1187480468750000000000000000
(.left false 187500000000000000000000000
(.right false 721875000000000000000000000
(.stop 47 t28343 t26781)
(.left true 1063159179687500000000000000
(.right true 213750000000000000000000000
(.stop 47 t28347 t26924)
(.left false 156250000000000000000000000
(.left true 1004451904296875000000000000
(.stop 47 t28344 t26785)
(.stop 47 t28345 t26785))
(.stop 63 t28346 t26785)))
(.right true 213750000000000000000000000
(.stop 31 t28351 t26924)
(.left false 156250000000000000000000000
(.left true 1124168701171875000000000000
(.stop 47 t28348 t26785)
(.stop 47 t28349 t26785))
(.stop 47 t28350 t26785)))))
(.right false 721875000000000000000000000
(.stop 47 t28352 t26781)
(.left true 1063159179687500000000000000
(.right true 213750000000000000000000000
(.stop 47 t28353 t26924)
(.stop 95 t28353 t26785))
(.right true 213750000000000000000000000
(.stop 31 t28356 t26924)
(.left false 218750000000000000000000000
(.stop 47 t28354 t26785)
(.stop 47 t28355 t26785))))))
(.left false 187500000000000000000000000
(.right false 721875000000000000000000000
(.stop 47 t28357 t26781)
(.left true 1321010742187500000000000000
(.right true 213750000000000000000000000
(.stop 31 t28358 t26924)
(.stop 47 t28358 t26785))
(.stop 47 t28359 t26782)))
(.left true 1321010742187500000000000000
(.right false 721875000000000000000000000
(.stop 31 t28360 t26781)
(.right true 213750000000000000000000000
(.stop 31 t28360 t26924)
(.stop 47 t28360 t26785)))
(.right false 721875000000000000000000000
(.stop 31 t28361 t26781)
(.stop 47 t28361 t26782))))))))))
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t28362 t26672)
(.left false 375000000000000000000000000
(.stop 47 t28363 t26673)
(.stop 63 t28364 t26673)))
(.left true 948046875000000000000000000
(.left false 375000000000000000000000000
(.right false 206250000000000000000000000
(.stop 31 t28365 t26672)
(.stop 47 t28365 t26673))
(.right false 206250000000000000000000000
(.stop 47 t28366 t26672)
(.stop 47 t28366 t26673)))
(.left false 375000000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t28367 t26729)
(.stop 47 t28368 t26729))
(.left true 1187480468750000000000000000
(.stop 47 t28369 t26729)
(.right false 206250000000000000000000000
(.stop 31 t28370 t26672)
(.stop 31 t28370 t26673))))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 47 t28371 t26679)
(.stop 63 t28371 t26678))
(.right true 213750000000000000000000000
(.stop 47 t28372 t26679)
(.right false 515625000000000000000000000
(.stop 47 t28372 t26692)
(.stop 63 t28372 t26693))))
(.right true 213750000000000000000000000
(.stop 63 t28364 t26679)
(.left true 358671875000000000000000000
(.stop 63 t28373 t26678)
(.right false 515625000000000000000000000
(.stop 47 t28374 t26692)
(.stop 63 t28374 t26693)))))
(.left false 375000000000000000000000000
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.stop 47 t28371 t26681)
(.stop 63 t28372 t26681))
(.left true 358671875000000000000000000
(.left false 312500000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28375 t26784)
(.stop 95 t28375 t26785))
(.right false 721875000000000000000000000
(.stop 63 t28376 t26784)
(.stop 95 t28376 t26785)))
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t28377 t26680)
(.right false 721875000000000000000000000
(.stop 47 t28378 t26784)
(.stop 63 t28378 t26785)))
(.left true 450761718750000000000000000
(.stop 95 t28379 t26680)
(.stop 95 t28380 t26680)))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.stop 47 t28373 t26681)
(.stop 63 t28374 t26681))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28373 t26784)
(.left false 437500000000000000000000000
(.stop 95 t28381 t26785)
(.stop 95 t28382 t26785)))
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 95 t28383 t26680)
(.right false 721875000000000000000000000
(.stop 63 t28384 t26784)
(.stop 95 t28384 t26785)))
(.left false 437500000000000000000000000
(.stop 95 t28385 t26680)
(.stop 95 t28386 t26680)))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.stop 63 t28387 t26677)
(.stop 63 t28388 t26677))
(.left true 745449218750000000000000000
(.stop 95 t28389 t26677)
(.stop 95 t28390 t26677)))
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.stop 47 t28387 t26681)
(.left false 312500000000000000000000000
(.right false 721875000000000000000000000
(.stop 47 t28391 t26784)
(.stop 63 t28391 t26785))
(.right false 721875000000000000000000000
(.stop 47 t28392 t26784)
(.stop 63 t28392 t26785))))
(.left false 312500000000000000000000000
(.right false 721875000000000000000000000
(.stop 47 t28393 t26781)
(.right true 213750000000000000000000000
(.stop 47 t28393 t26924)
(.left true 842143554687500000000000000
(.stop 63 t28394 t26785)
(.stop 63 t28395 t26785))))
(.right true 213750000000000000000000000
(.stop 47 t28396 t26681)
(.right false 721875000000000000000000000
(.stop 47 t28396 t26784)
(.stop 95 t28396 t26785)))))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.stop 47 t28389 t26681)
(.left false 437500000000000000000000000
(.stop 95 t28397 t26680)
(.stop 95 t28398 t26680)))
(.right true 213750000000000000000000000
(.stop 47 t28390 t26681)
(.left false 437500000000000000000000000
(.right false 721875000000000000000000000
(.stop 47 t28399 t26784)
(.stop 63 t28399 t26785))
(.right false 721875000000000000000000000
(.stop 47 t28400 t26784)
(.stop 63 t28400 t26785)))))))
(.left false 375000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t28367 t26677)
(.stop 47 t28368 t26677))
(.left true 1187480468750000000000000000
(.left false 312500000000000000000000000
(.right false 721875000000000000000000000
(.stop 47 t28401 t26781)
(.left true 1063159179687500000000000000
(.right true 213750000000000000000000000
(.stop 47 t28402 t26924)
(.stop 47 t28402 t26785))
(.right true 213750000000000000000000000
(.stop 31 t28403 t26924)
(.stop 47 t28403 t26785))))
(.right false 721875000000000000000000000
(.stop 47 t28404 t26781)
(.left true 1063159179687500000000000000
(.right true 213750000000000000000000000
(.stop 47 t28405 t26924)
(.stop 47 t28405 t26785))
(.right true 213750000000000000000000000
(.stop 31 t28406 t26924)
(.stop 47 t28406 t26785)))))
(.left false 312500000000000000000000000
(.left true 1321010742187500000000000000
(.right false 721875000000000000000000000
(.stop 47 t28407 t26781)
(.right true 213750000000000000000000000
(.stop 31 t28407 t26924)
(.stop 47 t28407 t26785)))
(.right false 721875000000000000000000000
(.stop 31 t28408 t26781)
(.stop 47 t28408 t26782)))
(.left true 1321010742187500000000000000
(.right false 721875000000000000000000000
(.stop 47 t28409 t26781)
(.stop 63 t28409 t26782))
(.right false 721875000000000000000000000
(.stop 31 t28410 t26781)
(.stop 47 t28410 t26782))))))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.left false 437500000000000000000000000
(.stop 47 t28411 t26677)
(.stop 47 t28412 t26677))
(.stop 63 t28370 t26677))
(.left true 1187480468750000000000000000
(.left false 437500000000000000000000000
(.right false 721875000000000000000000000
(.stop 47 t28411 t26781)
(.left true 1063159179687500000000000000
(.stop 63 t28413 t26782)
(.stop 63 t28414 t26782)))
(.right true 213750000000000000000000000
(.stop 47 t28412 t26681)
(.right false 721875000000000000000000000
(.stop 47 t28412 t26784)
(.stop 63 t28412 t26785))))
(.left false 437500000000000000000000000
(.left true 1321010742187500000000000000
(.right false 721875000000000000000000000
(.stop 47 t28415 t26781)
(.stop 47 t28415 t26782))
(.right false 721875000000000000000000000
(.stop 31 t28416 t26781)
(.stop 47 t28416 t26782)))
(.left true 1321010742187500000000000000
(.right false 721875000000000000000000000
(.stop 47 t28417 t26781)
(.stop 47 t28417 t26782))
(.right false 721875000000000000000000000
(.stop 31 t28418 t26781)
(.stop 47 t28418 t26782)))))))))))
(.left true 2937187500000000000000000000
(.left false 250000000000000000000000000
(.right false 412500000000000000000000000
(.left true 2126796875000000000000000000
(.left false 125000000000000000000000000
(.left true 1776855468750000000000000000
(.stop 31 t28419 t26729)
(.stop 31 t28420 t26729))
(.left true 1776855468750000000000000000
(.stop 31 t28421 t26729)
(.stop 31 t28422 t26729)))
(.left false 125000000000000000000000000
(.left true 2513574218750000000000000000
(.stop 31 t28423 t26729)
(.stop 31 t28424 t26729))
(.left true 2513574218750000000000000000
(.stop 31 t28425 t26729)
(.stop 31 t28426 t26729))))
(.left true 2126796875000000000000000000
(.left false 125000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1776855468750000000000000000
(.stop 31 t28419 t26677)
(.stop 31 t28420 t26677))
(.left true 1776855468750000000000000000
(.left false 62500000000000000000000000
(.left true 1615698242187500000000000000
(.right false 721875000000000000000000000
(.stop 31 t28427 t26781)
(.stop 47 t28427 t26782))
(.stop 31 t28428 t26733))
(.left true 1615698242187500000000000000
(.right false 721875000000000000000000000
(.stop 31 t28429 t26781)
(.stop 47 t28429 t26782))
(.stop 31 t28430 t26733)))
(.left true 1947221679687500000000000000
(.stop 31 t28431 t26733)
(.stop 31 t28432 t26733))))
(.right false 618750000000000000000000000
(.left true 1776855468750000000000000000
(.stop 31 t28421 t26677)
(.stop 31 t28422 t26677))
(.left true 1776855468750000000000000000
(.left false 187500000000000000000000000
(.left true 1615698242187500000000000000
(.right false 721875000000000000000000000
(.stop 31 t28433 t26781)
(.stop 47 t28433 t26782))
(.stop 31 t28434 t26733))
(.left true 1615698242187500000000000000
(.right false 721875000000000000000000000
(.stop 31 t28435 t26781)
(.stop 47 t28435 t26782))
(.stop 31 t28436 t26733)))
(.left false 187500000000000000000000000
(.stop 31 t28437 t26733)
(.stop 31 t28438 t26733)))))
(.left false 125000000000000000000000000
(.left true 2513574218750000000000000000
(.right false 618750000000000000000000000
(.stop 31 t28423 t26677)
(.stop 31 t28423 t26733))
(.right false 618750000000000000000000000
(.stop 23 t28424 t26677)
(.stop 23 t28424 t26733)))
(.left true 2513574218750000000000000000
(.right false 618750000000000000000000000
(.stop 31 t28425 t26677)
(.stop 31 t28425 t26733))
(.right false 618750000000000000000000000
(.stop 23 t28426 t26677)
(.stop 31 t28426 t26733))))))
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left false 375000000000000000000000000
(.left true 1776855468750000000000000000
(.stop 47 t28439 t26729)
(.right false 206250000000000000000000000
(.stop 31 t28440 t26672)
(.stop 31 t28440 t26673)))
(.left true 1776855468750000000000000000
(.right false 206250000000000000000000000
(.stop 31 t28441 t26672)
(.stop 31 t28441 t26673))
(.right false 206250000000000000000000000
(.stop 47 t28442 t26672)
(.left false 437500000000000000000000000
(.stop 31 t28443 t26673)
(.stop 31 t28444 t26673)))))
(.left false 375000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1776855468750000000000000000
(.stop 47 t28439 t26677)
(.stop 31 t28440 t26677))
(.left true 1776855468750000000000000000
(.left false 312500000000000000000000000
(.left true 1615698242187500000000000000
(.right false 721875000000000000000000000
(.stop 31 t28445 t26781)
(.stop 47 t28445 t26782))
(.stop 31 t28446 t26733))
(.left true 1615698242187500000000000000
(.stop 47 t28447 t26733)
(.stop 31 t28448 t26733)))
(.left false 312500000000000000000000000
(.stop 31 t28449 t26733)
(.stop 31 t28450 t26733))))
(.right false 618750000000000000000000000
(.left true 1776855468750000000000000000
(.stop 47 t28441 t26677)
(.left false 437500000000000000000000000
(.stop 31 t28443 t26677)
(.stop 31 t28444 t26677)))
(.left true 1776855468750000000000000000
(.left false 437500000000000000000000000
(.left true 1615698242187500000000000000
(.stop 47 t28451 t26733)
(.stop 31 t28452 t26733))
(.left true 1615698242187500000000000000
(.stop 47 t28453 t26733)
(.stop 47 t28454 t26733)))
(.left false 437500000000000000000000000
(.stop 31 t28443 t26733)
(.stop 47 t28444 t26733))))))
(.right false 412500000000000000000000000
(.left false 375000000000000000000000000
(.left true 2513574218750000000000000000
(.right false 206250000000000000000000000
(.stop 31 t28455 t26672)
(.stop 31 t28455 t26673))
(.left false 312500000000000000000000000
(.stop 23 t28456 t26729)
(.stop 31 t28457 t26729)))
(.left true 2513574218750000000000000000
(.left false 437500000000000000000000000
(.stop 31 t28458 t26729)
(.right false 206250000000000000000000000
(.stop 31 t28459 t26672)
(.stop 31 t28459 t26673)))
(.left false 437500000000000000000000000
(.stop 31 t28460 t26729)
(.left true 2720776367187500000000000000
(.stop 31 t28461 t26729)
(.stop 23 t28462 t26729)))))
(.left false 375000000000000000000000000
(.left true 2513574218750000000000000000
(.right false 618750000000000000000000000
(.stop 31 t28455 t26677)
(.stop 31 t28455 t26733))
(.right false 618750000000000000000000000
(.stop 31 t28463 t26677)
(.left false 312500000000000000000000000
(.stop 23 t28456 t26733)
(.stop 23 t28457 t26733))))
(.left true 2513574218750000000000000000
(.right false 618750000000000000000000000
(.left false 437500000000000000000000000
(.stop 31 t28458 t26677)
(.stop 31 t28459 t26677))
(.left false 437500000000000000000000000
(.stop 31 t28458 t26733)
(.stop 31 t28459 t26733)))
(.right false 618750000000000000000000000
(.left false 437500000000000000000000000
(.stop 23 t28460 t26677)
(.stop 31 t28464 t26677))
(.left false 437500000000000000000000000
(.stop 31 t28460 t26733)
(.stop 31 t28464 t26733))))))))
(.left false 250000000000000000000000000
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.left false 125000000000000000000000000
(.left true 3397636718750000000000000000
(.stop 23 t28465 t26729)
(.stop 23 t28466 t26729))
(.left true 3397636718750000000000000000
(.stop 23 t28467 t26729)
(.stop 23 t28468 t26729)))
(.left false 125000000000000000000000000
(.left true 3397636718750000000000000000
(.right false 618750000000000000000000000
(.stop 23 t28465 t26677)
(.stop 23 t28465 t26733))
(.stop 23 t28466 t26804))
(.left true 3397636718750000000000000000
(.right false 618750000000000000000000000
(.stop 23 t28467 t26677)
(.stop 23 t28467 t26733))
(.stop 31 t28468 t26804))))
(.right false 412500000000000000000000000
(.left false 125000000000000000000000000
(.left true 4429042968750000000000000000
(.stop 23 t28469 t26729)
(.stop 23 t28470 t26729))
(.left true 4429042968750000000000000000
(.stop 23 t28471 t26729)
(.stop 23 t28472 t26729)))
(.left false 125000000000000000000000000
(.left true 4429042968750000000000000000
(.stop 23 t28469 t26804)
(.stop 23 t28470 t26804))
(.left true 4429042968750000000000000000
(.stop 23 t28471 t26804)
(.stop 23 t28472 t26804)))))
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.left false 375000000000000000000000000
(.left true 3397636718750000000000000000
(.left false 312500000000000000000000000
(.stop 23 t28473 t26729)
(.stop 23 t28474 t26729))
(.stop 23 t28475 t26729))
(.left true 3397636718750000000000000000
(.left false 437500000000000000000000000
(.stop 23 t28476 t26729)
(.stop 31 t28477 t26729))
(.left false 437500000000000000000000000
(.stop 23 t28478 t26729)
(.stop 23 t28479 t26729))))
(.left false 375000000000000000000000000
(.left true 3397636718750000000000000000
(.right false 618750000000000000000000000
(.stop 23 t28480 t26677)
(.stop 31 t28480 t26733))
(.right false 618750000000000000000000000
(.stop 23 t28475 t26677)
(.stop 23 t28475 t26733)))
(.left true 3397636718750000000000000000
(.right false 618750000000000000000000000
(.left false 437500000000000000000000000
(.stop 23 t28476 t26677)
(.stop 23 t28477 t26677))
(.left false 437500000000000000000000000
(.stop 23 t28476 t26733)
(.stop 23 t28477 t26733)))
(.right false 618750000000000000000000000
(.stop 23 t28481 t26677)
(.stop 31 t28481 t26733)))))
(.left false 375000000000000000000000000
(.right false 412500000000000000000000000
(.left true 4429042968750000000000000000
(.stop 23 t28482 t26729)
(.stop 23 t28483 t26729))
(.left true 4429042968750000000000000000
(.stop 23 t28482 t26804)
(.stop 23 t28483 t26804)))
(.right false 412500000000000000000000000
(.left true 4429042968750000000000000000
(.stop 23 t28484 t26729)
(.stop 23 t28485 t26729))
(.left true 4429042968750000000000000000
(.right false 618750000000000000000000000
(.stop 23 t28484 t26677)
(.stop 23 t28484 t26733))
(.stop 23 t28485 t26804))))))))
(.left true 1463750000000000000000000000
(.left false 750000000000000000000000000
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t28486 t26672)
(.left false 625000000000000000000000000
(.right false 309375000000000000000000000
(.stop 47 t28487 t26685)
(.stop 47 t28487 t26687))
(.right false 309375000000000000000000000
(.stop 47 t28488 t26685)
(.stop 47 t28488 t26687))))
(.left true 948046875000000000000000000
(.left false 625000000000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t28489 t26672)
(.left true 745449218750000000000000000
(.stop 47 t28490 t26673)
(.stop 47 t28491 t26673)))
(.right false 206250000000000000000000000
(.stop 47 t28492 t26672)
(.right false 309375000000000000000000000
(.stop 47 t28492 t26685)
(.stop 47 t28492 t26687))))
(.left false 625000000000000000000000000
(.left true 1187480468750000000000000000
(.right false 206250000000000000000000000
(.stop 31 t28493 t26672)
(.stop 47 t28493 t26673))
(.right false 206250000000000000000000000
(.stop 31 t28494 t26672)
(.stop 47 t28494 t26673)))
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.stop 31 t28495 t26672)
(.stop 47 t28496 t26672))
(.left true 1187480468750000000000000000
(.stop 47 t28495 t26673)
(.stop 47 t28496 t26673))))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t28487 t26679)
(.left true 358671875000000000000000000
(.stop 63 t28497 t26678)
(.right false 515625000000000000000000000
(.stop 47 t28498 t26692)
(.stop 63 t28498 t26693))))
(.right true 213750000000000000000000000
(.stop 63 t28488 t26679)
(.right false 515625000000000000000000000
(.stop 63 t28488 t26692)
(.left true 358671875000000000000000000
(.stop 63 t28499 t26693)
(.stop 63 t28500 t26693)))))
(.left false 625000000000000000000000000
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.stop 47 t28497 t26681)
(.stop 63 t28498 t26681))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t28497 t26784)
(.right true 267187500000000000000000000
(.stop 95 t28497 t26872)
(.stop 127 t28497 t26871)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28501 t26784)
(.right true 267187500000000000000000000
(.stop 63 t28501 t26872)
(.stop 127 t28501 t26871)))
(.right false 721875000000000000000000000
(.stop 63 t28502 t26784)
(.stop 95 t28502 t26785)))))
(.right true 213750000000000000000000000
(.stop 95 t28488 t26681)
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t28499 t26701)
(.right false 721875000000000000000000000
(.stop 95 t28499 t26875)
(.stop 127 t28499 t26871)))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.stop 95 t28503 t26701)
(.right false 721875000000000000000000000
(.stop 63 t28503 t26875)
(.stop 127 t28503 t26871)))
(.right false 721875000000000000000000000
(.stop 63 t28504 t26784)
(.right true 267187500000000000000000000
(.stop 63 t28504 t26872)
(.stop 95 t28504 t26871))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.stop 47 t28490 t26679)
(.stop 47 t28490 t26678))
(.right true 213750000000000000000000000
(.stop 47 t28491 t26679)
(.stop 47 t28491 t26678)))
(.right true 213750000000000000000000000
(.stop 63 t28492 t26679)
(.left true 745449218750000000000000000
(.stop 63 t28505 t26678)
(.stop 63 t28506 t26678))))
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.stop 47 t28490 t26681)
(.left false 562500000000000000000000000
(.stop 95 t28507 t26680)
(.stop 63 t28508 t26680)))
(.right true 213750000000000000000000000
(.stop 47 t28491 t26681)
(.left false 562500000000000000000000000
(.stop 95 t28509 t26680)
(.stop 63 t28510 t26680))))
(.right true 213750000000000000000000000
(.left true 745449218750000000000000000
(.stop 47 t28505 t26681)
(.stop 47 t28506 t26681))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28505 t26784)
(.stop 95 t28505 t26785))
(.left false 687500000000000000000000000
(.stop 63 t28511 t26680)
(.stop 63 t28512 t26680))))))
(.left false 625000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.left false 562500000000000000000000000
(.stop 47 t28513 t26677)
(.stop 47 t28514 t26677))
(.left false 562500000000000000000000000
(.stop 47 t28515 t26677)
(.stop 47 t28516 t26677)))
(.left true 1187480468750000000000000000
(.left false 562500000000000000000000000
(.right true 213750000000000000000000000
(.stop 47 t28513 t26681)
(.right false 721875000000000000000000000
(.stop 47 t28513 t26784)
(.stop 63 t28513 t26785)))
(.right true 213750000000000000000000000
(.stop 47 t28514 t26681)
(.stop 63 t28514 t26680)))
(.left false 562500000000000000000000000
(.left true 1321010742187500000000000000
(.stop 63 t28517 t26733)
(.stop 47 t28518 t26733))
(.left true 1321010742187500000000000000
(.stop 63 t28519 t26733)
(.stop 47 t28520 t26733)))))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.right true 213750000000000000000000000
(.stop 47 t28495 t26679)
(.stop 63 t28495 t26678))
(.left false 687500000000000000000000000
(.stop 47 t28521 t26677)
(.stop 47 t28522 t26677)))
(.left true 1187480468750000000000000000
(.right true 213750000000000000000000000
(.stop 63 t28495 t26681)
(.left false 687500000000000000000000000
(.stop 63 t28523 t26680)
(.stop 63 t28524 t26680)))
(.left false 687500000000000000000000000
(.left true 1321010742187500000000000000
(.stop 63 t28525 t26733)
(.stop 47 t28526 t26733))
(.right true 213750000000000000000000000
(.stop 47 t28522 t26681)
(.stop 63 t28522 t26680)))))))))
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t28527 t26672)
(.right false 309375000000000000000000000
(.stop 47 t28527 t26685)
(.left false 875000000000000000000000000
(.stop 47 t28528 t26687)
(.stop 47 t28529 t26687))))
(.left true 948046875000000000000000000
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.stop 47 t28530 t26672)
(.stop 47 t28531 t26672))
(.left false 875000000000000000000000000
(.right false 309375000000000000000000000
(.stop 47 t28530 t26685)
(.stop 47 t28530 t26687))
(.right false 309375000000000000000000000
(.stop 47 t28531 t26685)
(.stop 47 t28531 t26687))))
(.left false 875000000000000000000000000
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t28532 t26672)
(.stop 47 t28533 t26672))
(.left true 1187480468750000000000000000
(.stop 47 t28532 t26673)
(.stop 47 t28533 t26673)))
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t28534 t26672)
(.stop 47 t28535 t26672))
(.left true 1187480468750000000000000000
(.stop 47 t28534 t26673)
(.stop 95 t28535 t26673))))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.right true 213750000000000000000000000
(.left false 875000000000000000000000000
(.stop 63 t28528 t26679)
(.stop 63 t28529 t26679))
(.left false 875000000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t28528 t26692)
(.left true 358671875000000000000000000
(.stop 63 t28536 t26693)
(.stop 63 t28537 t26693)))
(.right false 515625000000000000000000000
(.stop 63 t28529 t26692)
(.left true 358671875000000000000000000
(.stop 63 t28538 t26693)
(.stop 63 t28539 t26693)))))
(.right true 213750000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t28528 t26681)
(.stop 63 t28529 t26681))
(.left false 875000000000000000000000000
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t28536 t26701)
(.right false 721875000000000000000000000
(.stop 95 t28536 t26875)
(.stop 159 t28536 t26871)))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.stop 95 t28540 t26701)
(.right false 721875000000000000000000000
(.stop 95 t28540 t26875)
(.stop 127 t28540 t26871)))
(.right true 267187500000000000000000000
(.stop 95 t28541 t26701)
(.right false 721875000000000000000000000
(.stop 63 t28541 t26875)
(.stop 127 t28541 t26871)))))
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t28538 t26701)
(.right false 721875000000000000000000000
(.stop 95 t28538 t26875)
(.stop 159 t28538 t26871)))
(.right true 267187500000000000000000000
(.stop 255 t28539 t26701)
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 95 t28542 t26875)
(.stop 127 t28542 t26871))
(.right false 721875000000000000000000000
(.stop 95 t28543 t26875)
(.stop 127 t28543 t26871))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t28530 t26679)
(.left true 745449218750000000000000000
(.stop 63 t28544 t26678)
(.stop 63 t28545 t26678)))
(.right true 213750000000000000000000000
(.stop 63 t28531 t26679)
(.left true 745449218750000000000000000
(.stop 63 t28546 t26678)
(.stop 63 t28547 t26678))))
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.stop 127 t28530 t26681)
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28544 t26784)
(.stop 95 t28544 t26785))
(.stop 95 t28545 t26680)))
(.right true 213750000000000000000000000
(.stop 95 t28531 t26681)
(.left true 745449218750000000000000000
(.right true 267187500000000000000000000
(.stop 63 t28546 t26701)
(.right false 721875000000000000000000000
(.stop 63 t28546 t26875)
(.stop 95 t28546 t26871)))
(.right false 721875000000000000000000000
(.stop 63 t28547 t26784)
(.stop 63 t28547 t26785))))))
(.left false 875000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.right true 213750000000000000000000000
(.stop 47 t28532 t26679)
(.stop 63 t28532 t26678))
(.left false 812500000000000000000000000
(.stop 47 t28548 t26677)
(.stop 47 t28549 t26677)))
(.left true 1187480468750000000000000000
(.right true 213750000000000000000000000
(.stop 63 t28532 t26681)
(.left false 812500000000000000000000000
(.stop 63 t28550 t26680)
(.stop 63 t28551 t26680)))
(.left false 812500000000000000000000000
(.right true 213750000000000000000000000
(.stop 47 t28548 t26681)
(.stop 47 t28548 t26680))
(.stop 63 t28549 t26733))))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.right true 213750000000000000000000000
(.stop 47 t28534 t26679)
(.stop 63 t28534 t26678))
(.left false 937500000000000000000000000
(.stop 47 t28552 t26677)
(.stop 47 t28553 t26677)))
(.left true 1187480468750000000000000000
(.right true 213750000000000000000000000
(.stop 47 t28534 t26681)
(.stop 95 t28534 t26680))
(.right true 213750000000000000000000000
(.stop 63 t28535 t26681)
(.left false 937500000000000000000000000
(.stop 47 t28552 t26680)
(.stop 47 t28553 t26680))))))))))
(.left false 750000000000000000000000000
(.left true 2937187500000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left false 625000000000000000000000000
(.left true 1776855468750000000000000000
(.right false 206250000000000000000000000
(.stop 47 t28554 t26672)
(.stop 47 t28554 t26673))
(.left false 562500000000000000000000000
(.right false 206250000000000000000000000
(.stop 31 t28555 t26672)
(.stop 31 t28555 t26673))
(.right false 206250000000000000000000000
(.stop 47 t28556 t26672)
(.stop 47 t28556 t26673))))
(.left true 1776855468750000000000000000
(.right false 206250000000000000000000000
(.stop 47 t28557 t26672)
(.left false 687500000000000000000000000
(.stop 47 t28558 t26673)
(.stop 47 t28559 t26673)))
(.left false 687500000000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t28560 t26672)
(.left true 1947221679687500000000000000
(.stop 31 t28561 t26673)
(.stop 31 t28562 t26673)))
(.right false 206250000000000000000000000
(.left true 1947221679687500000000000000
(.stop 31 t28563 t26672)
(.stop 31 t28564 t26672))
(.left true 1947221679687500000000000000
(.stop 31 t28563 t26673)
(.stop 47 t28564 t26673))))))
(.left false 625000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1776855468750000000000000000
(.left false 562500000000000000000000000
(.stop 31 t28565 t26677)
(.stop 47 t28566 t26677))
(.left false 562500000000000000000000000
(.stop 47 t28555 t26677)
(.stop 47 t28556 t26677)))
(.left true 1776855468750000000000000000
(.left false 562500000000000000000000000
(.left true 1615698242187500000000000000
(.stop 47 t28567 t26733)
(.stop 47 t28568 t26733))
(.left true 1615698242187500000000000000
(.stop 47 t28569 t26733)
(.stop 47 t28570 t26733)))
(.left false 562500000000000000000000000
(.stop 47 t28555 t26733)
(.left true 1947221679687500000000000000
(.stop 31 t28571 t26733)
(.stop 31 t28572 t26733)))))
(.right false 618750000000000000000000000
(.left true 1776855468750000000000000000
(.left false 687500000000000000000000000
(.stop 47 t28558 t26677)
(.stop 47 t28559 t26677))
(.left false 687500000000000000000000000
(.left true 1947221679687500000000000000
(.stop 31 t28561 t26677)
(.stop 31 t28562 t26677))
(.left true 1947221679687500000000000000
(.stop 47 t28563 t26677)
(.stop 47 t28564 t26677))))
(.left true 1776855468750000000000000000
(.left false 687500000000000000000000000
(.stop 63 t28558 t26733)
(.stop 63 t28559 t26733))
(.left false 687500000000000000000000000
(.left true 1947221679687500000000000000
(.stop 47 t28561 t26733)
(.stop 47 t28562 t26733))
(.left true 1947221679687500000000000000
(.stop 47 t28563 t26733)
(.stop 47 t28564 t26733)))))))
(.left false 625000000000000000000000000
(.right false 412500000000000000000000000
(.left true 2513574218750000000000000000
(.left false 562500000000000000000000000
(.right false 206250000000000000000000000
(.stop 31 t28573 t26672)
(.stop 31 t28573 t26673))
(.left true 2315581054687500000000000000
(.right false 206250000000000000000000000
(.stop 31 t28574 t26672)
(.stop 31 t28574 t26673))
(.stop 47 t28575 t26729)))
(.left false 562500000000000000000000000
(.left true 2720776367187500000000000000
(.stop 31 t28576 t26729)
(.stop 31 t28577 t26729))
(.left true 2720776367187500000000000000
(.stop 47 t28578 t26729)
(.stop 31 t28579 t26729))))
(.left true 2513574218750000000000000000
(.right false 618750000000000000000000000
(.left false 562500000000000000000000000
(.stop 47 t28573 t26677)
(.left true 2315581054687500000000000000
(.stop 31 t28574 t26677)
(.stop 31 t28575 t26677)))
(.left false 562500000000000000000000000
(.left true 2315581054687500000000000000
(.stop 31 t28580 t26733)
(.stop 31 t28581 t26733))
(.left true 2315581054687500000000000000
(.stop 31 t28574 t26733)
(.stop 31 t28575 t26733))))
(.right false 618750000000000000000000000
(.left false 562500000000000000000000000
(.left true 2720776367187500000000000000
(.stop 23 t28576 t26677)
(.stop 23 t28577 t26677))
(.left true 2720776367187500000000000000
(.stop 31 t28578 t26677)
(.stop 23 t28579 t26677)))
(.left false 562500000000000000000000000
(.left true 2720776367187500000000000000
(.stop 31 t28576 t26733)
(.stop 23 t28577 t26733))
(.left true 2720776367187500000000000000
(.stop 31 t28578 t26733)
(.stop 31 t28579 t26733))))))
(.right false 412500000000000000000000000
(.left true 2513574218750000000000000000
(.left false 687500000000000000000000000
(.left true 2315581054687500000000000000
(.right false 206250000000000000000000000
(.stop 31 t28582 t26672)
(.stop 31 t28582 t26673))
(.right false 206250000000000000000000000
(.stop 31 t28583 t26672)
(.stop 31 t28583 t26673)))
(.left true 2315581054687500000000000000
(.right false 206250000000000000000000000
(.stop 31 t28584 t26672)
(.stop 47 t28584 t26673))
(.right false 206250000000000000000000000
(.stop 31 t28585 t26672)
(.stop 47 t28585 t26673))))
(.left false 687500000000000000000000000
(.left true 2720776367187500000000000000
(.right false 206250000000000000000000000
(.stop 31 t28586 t26672)
(.stop 31 t28586 t26673))
(.right false 206250000000000000000000000
(.stop 31 t28587 t26672)
(.stop 31 t28587 t26673)))
(.left true 2720776367187500000000000000
(.right false 206250000000000000000000000
(.stop 31 t28588 t26672)
(.stop 47 t28588 t26673))
(.right false 206250000000000000000000000
(.stop 31 t28589 t26672)
(.stop 31 t28589 t26673)))))
(.left true 2513574218750000000000000000
(.right false 618750000000000000000000000
(.left false 687500000000000000000000000
(.left true 2315581054687500000000000000
(.stop 47 t28582 t26677)
(.stop 31 t28583 t26677))
(.left true 2315581054687500000000000000
(.stop 47 t28584 t26677)
(.stop 47 t28585 t26677)))
(.left false 687500000000000000000000000
(.left true 2315581054687500000000000000
(.stop 47 t28582 t26733)
(.stop 47 t28583 t26733))
(.left true 2315581054687500000000000000
(.right false 721875000000000000000000000
(.stop 47 t28584 t26781)
(.stop 47 t28584 t26782))
(.right false 721875000000000000000000000
(.stop 47 t28585 t26781)
(.stop 47 t28585 t26782)))))
(.right false 618750000000000000000000000
(.left false 687500000000000000000000000
(.left true 2720776367187500000000000000
(.stop 31 t28586 t26677)
(.stop 31 t28587 t26677))
(.left true 2720776367187500000000000000
(.stop 47 t28588 t26677)
(.stop 47 t28589 t26677)))
(.left false 687500000000000000000000000
(.left true 2720776367187500000000000000
(.stop 47 t28586 t26733)
(.stop 31 t28587 t26733))
(.left true 2720776367187500000000000000
(.right false 721875000000000000000000000
(.stop 47 t28588 t26781)
(.stop 47 t28588 t26782))
(.left false 718750000000000000000000000
(.stop 31 t28590 t26733)
(.stop 31 t28591 t26733)))))))))
(.left true 3894921875000000000000000000
(.left false 625000000000000000000000000
(.right false 412500000000000000000000000
(.left true 3397636718750000000000000000
(.left false 562500000000000000000000000
(.left true 3162807617187500000000000000
(.stop 23 t28592 t26729)
(.stop 23 t28593 t26729))
(.left true 3162807617187500000000000000
(.stop 23 t28594 t26729)
(.stop 23 t28595 t26729)))
(.left false 562500000000000000000000000
(.stop 23 t28596 t26729)
(.stop 23 t28597 t26729)))
(.left true 3397636718750000000000000000
(.right false 618750000000000000000000000
(.left false 562500000000000000000000000
(.stop 31 t28598 t26677)
(.left true 3162807617187500000000000000
(.stop 23 t28594 t26677)
(.stop 23 t28595 t26677)))
(.left false 562500000000000000000000000
(.stop 31 t28598 t26733)
(.left true 3162807617187500000000000000
(.stop 23 t28594 t26733)
(.stop 23 t28595 t26733))))
(.left false 562500000000000000000000000
(.right false 618750000000000000000000000
(.stop 23 t28596 t26677)
(.stop 23 t28596 t26733))
(.right false 618750000000000000000000000
(.stop 23 t28597 t26677)
(.stop 23 t28597 t26733)))))
(.right false 412500000000000000000000000
(.left true 3397636718750000000000000000
(.left false 687500000000000000000000000
(.left true 3162807617187500000000000000
(.stop 31 t28599 t26729)
(.stop 23 t28600 t26729))
(.left true 3162807617187500000000000000
(.right false 206250000000000000000000000
(.stop 31 t28601 t26672)
(.stop 31 t28601 t26673))
(.stop 31 t28602 t26729)))
(.left false 687500000000000000000000000
(.left true 3641674804687500000000000000
(.stop 23 t28603 t26729)
(.stop 23 t28604 t26729))
(.left true 3641674804687500000000000000
(.stop 23 t28605 t26729)
(.stop 23 t28606 t26729))))
(.left true 3397636718750000000000000000
(.left false 687500000000000000000000000
(.right false 618750000000000000000000000
(.left true 3162807617187500000000000000
(.stop 23 t28599 t26677)
(.stop 23 t28600 t26677))
(.left true 3162807617187500000000000000
(.stop 31 t28599 t26733)
(.stop 23 t28600 t26733)))
(.right false 618750000000000000000000000
(.left true 3162807617187500000000000000
(.stop 31 t28601 t26677)
(.stop 23 t28602 t26677))
(.left true 3162807617187500000000000000
(.stop 31 t28601 t26733)
(.stop 23 t28602 t26733))))
(.left false 687500000000000000000000000
(.right false 618750000000000000000000000
(.stop 23 t28607 t26677)
(.stop 31 t28607 t26733))
(.right false 618750000000000000000000000
(.left true 3641674804687500000000000000
(.stop 23 t28605 t26677)
(.stop 23 t28606 t26677))
(.left true 3641674804687500000000000000
(.stop 23 t28605 t26733)
(.stop 23 t28606 t26733)))))))
(.left false 625000000000000000000000000
(.left true 4429042968750000000000000000
(.right false 412500000000000000000000000
(.left false 562500000000000000000000000
(.stop 23 t28608 t26729)
(.stop 23 t28609 t26729))
(.left false 562500000000000000000000000
(.stop 23 t28608 t26804)
(.stop 23 t28609 t26804)))
(.right false 412500000000000000000000000
(.stop 23 t28610 t26729)
(.left false 562500000000000000000000000
(.stop 23 t28611 t26804)
(.stop 23 t28612 t26804))))
(.left true 4429042968750000000000000000
(.right false 412500000000000000000000000
(.left false 687500000000000000000000000
(.stop 23 t28613 t26729)
(.stop 23 t28614 t26729))
(.left false 687500000000000000000000000
(.left true 4157377929687500000000000000
(.stop 23 t28615 t26804)
(.stop 23 t28616 t26804))
(.left true 4157377929687500000000000000
(.stop 23 t28617 t26804)
(.stop 23 t28618 t26804))))
(.right false 412500000000000000000000000
(.left false 687500000000000000000000000
(.stop 15 t28619 t26729)
(.stop 23 t28620 t26729))
(.left false 687500000000000000000000000
(.stop 23 t28619 t26804)
(.stop 23 t28620 t26804)))))))
(.left true 2937187500000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left false 875000000000000000000000000
(.left true 1776855468750000000000000000
(.right false 206250000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t28621 t26672)
(.stop 47 t28622 t26672))
(.left false 812500000000000000000000000
(.stop 47 t28621 t26673)
(.stop 47 t28622 t26673)))
(.left false 812500000000000000000000000
(.right false 206250000000000000000000000
(.left true 1947221679687500000000000000
(.stop 31 t28623 t26672)
(.stop 47 t28624 t26672))
(.left true 1947221679687500000000000000
(.stop 47 t28623 t26673)
(.stop 47 t28624 t26673)))
(.right false 206250000000000000000000000
(.left true 1947221679687500000000000000
(.stop 47 t28625 t26672)
(.stop 47 t28626 t26672))
(.left true 1947221679687500000000000000
(.stop 47 t28625 t26673)
(.stop 47 t28626 t26673)))))
(.left true 1776855468750000000000000000
(.right false 206250000000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t28627 t26672)
(.stop 47 t28628 t26672))
(.left false 937500000000000000000000000
(.stop 47 t28627 t26673)
(.stop 63 t28628 t26673)))
(.left false 937500000000000000000000000
(.right false 206250000000000000000000000
(.left true 1947221679687500000000000000
(.stop 47 t28629 t26672)
(.stop 47 t28630 t26672))
(.left true 1947221679687500000000000000
(.stop 47 t28629 t26673)
(.stop 63 t28630 t26673)))
(.right false 206250000000000000000000000
(.left true 1947221679687500000000000000
(.stop 47 t28631 t26672)
(.stop 47 t28632 t26672))
(.left true 1947221679687500000000000000
(.stop 47 t28631 t26673)
(.left false 968750000000000000000000000
(.stop 47 t28633 t26673)
(.stop 47 t28634 t26673)))))))
(.left false 875000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1776855468750000000000000000
(.left false 812500000000000000000000000
(.stop 47 t28621 t26677)
(.stop 63 t28622 t26677))
(.left false 812500000000000000000000000
(.left true 1947221679687500000000000000
(.stop 47 t28623 t26677)
(.stop 47 t28624 t26677))
(.left true 1947221679687500000000000000
(.stop 47 t28625 t26677)
(.stop 95 t28626 t26677))))
(.left true 1776855468750000000000000000
(.left false 812500000000000000000000000
(.stop 63 t28621 t26733)
(.left true 1615698242187500000000000000
(.stop 47 t28635 t26733)
(.stop 47 t28636 t26733)))
(.left false 812500000000000000000000000
(.left true 1947221679687500000000000000
(.stop 47 t28623 t26733)
(.stop 95 t28624 t26733))
(.left true 1947221679687500000000000000
(.stop 47 t28625 t26733)
(.right false 721875000000000000000000000
(.stop 47 t28626 t26781)
(.stop 47 t28626 t26782))))))
(.right false 618750000000000000000000000
(.left true 1776855468750000000000000000
(.left false 937500000000000000000000000
(.left true 1615698242187500000000000000
(.stop 47 t28637 t26677)
(.stop 47 t28638 t26677))
(.left true 1615698242187500000000000000
(.stop 47 t28639 t26677)
(.stop 47 t28640 t26677)))
(.left false 937500000000000000000000000
(.left true 1947221679687500000000000000
(.stop 47 t28629 t26677)
(.right false 515625000000000000000000000
(.stop 47 t28630 t26773)
(.stop 47 t28630 t26774)))
(.left true 1947221679687500000000000000
(.stop 63 t28631 t26677)
(.right false 515625000000000000000000000
(.stop 47 t28632 t26773)
(.stop 63 t28632 t26774)))))
(.left true 1776855468750000000000000000
(.left false 937500000000000000000000000
(.left true 1615698242187500000000000000
(.stop 47 t28637 t26733)
(.stop 47 t28638 t26733))
(.right true 213750000000000000000000000
(.stop 63 t28628 t26681)
(.stop 47 t28628 t26680)))
(.left false 937500000000000000000000000
(.left true 1947221679687500000000000000
(.stop 63 t28629 t26733)
(.right false 721875000000000000000000000
(.stop 63 t28630 t26781)
(.stop 63 t28630 t26782)))
(.left true 1947221679687500000000000000
(.stop 95 t28631 t26733)
(.right true 213750000000000000000000000
(.left false 968750000000000000000000000
(.stop 47 t28633 t26681)
(.stop 47 t28634 t26681))
(.stop 47 t28632 t26680))))))))
(.left false 875000000000000000000000000
(.right false 412500000000000000000000000
(.left true 2513574218750000000000000000
(.left false 812500000000000000000000000
(.left true 2315581054687500000000000000
(.right false 206250000000000000000000000
(.stop 47 t28641 t26672)
(.stop 47 t28641 t26673))
(.right false 206250000000000000000000000
(.stop 47 t28642 t26672)
(.left false 781250000000000000000000000
(.stop 31 t28643 t26673)
(.stop 47 t28644 t26673))))
(.left true 2315581054687500000000000000
(.right false 206250000000000000000000000
(.stop 47 t28645 t26672)
(.left false 843750000000000000000000000
(.stop 47 t28646 t26673)
(.stop 47 t28647 t26673)))
(.right false 206250000000000000000000000
(.left false 843750000000000000000000000
(.stop 47 t28648 t26672)
(.stop 47 t28649 t26672))
(.left false 843750000000000000000000000
(.stop 47 t28648 t26673)
(.stop 47 t28649 t26673)))))
(.left false 812500000000000000000000000
(.left true 2720776367187500000000000000
(.right false 206250000000000000000000000
(.stop 63 t28650 t26672)
(.left false 781250000000000000000000000
(.stop 31 t28651 t26673)
(.stop 47 t28652 t26673)))
(.right false 206250000000000000000000000
(.stop 47 t28653 t26672)
(.left false 781250000000000000000000000
(.stop 31 t28654 t26673)
(.stop 31 t28655 t26673))))
(.left true 2720776367187500000000000000
(.right false 206250000000000000000000000
(.left false 843750000000000000000000000
(.stop 47 t28656 t26672)
(.stop 47 t28657 t26672))
(.left false 843750000000000000000000000
(.stop 47 t28656 t26673)
(.stop 47 t28657 t26673)))
(.right false 206250000000000000000000000
(.left false 843750000000000000000000000
(.stop 31 t28658 t26672)
(.stop 47 t28659 t26672))
(.left false 843750000000000000000000000
(.stop 31 t28658 t26673)
(.stop 47 t28659 t26673))))))
(.left true 2513574218750000000000000000
(.right false 618750000000000000000000000
(.left false 812500000000000000000000000
(.left true 2315581054687500000000000000
(.left false 781250000000000000000000000
(.stop 47 t28660 t26677)
(.stop 47 t28661 t26677))
(.left false 781250000000000000000000000
(.stop 47 t28643 t26677)
(.stop 47 t28644 t26677)))
(.left true 2315581054687500000000000000
(.left false 843750000000000000000000000
(.stop 47 t28646 t26677)
(.stop 127 t28647 t26677))
(.left false 843750000000000000000000000
(.stop 95 t28648 t26677)
(.right false 515625000000000000000000000
(.stop 47 t28649 t26773)
(.stop 47 t28649 t26774)))))
(.left false 812500000000000000000000000
(.left true 2315581054687500000000000000
(.right false 721875000000000000000000000
(.stop 47 t28641 t26781)
(.stop 47 t28641 t26782))
(.right false 721875000000000000000000000
(.stop 63 t28642 t26781)
(.left false 781250000000000000000000000
(.stop 47 t28643 t26782)
(.stop 47 t28644 t26782))))
(.left true 2315581054687500000000000000
(.right false 721875000000000000000000000
(.left false 843750000000000000000000000
(.stop 47 t28646 t26781)
(.stop 47 t28647 t26781))
(.left false 843750000000000000000000000
(.stop 47 t28646 t26782)
(.stop 47 t28647 t26782)))
(.left false 843750000000000000000000000
(.right false 721875000000000000000000000
(.stop 47 t28648 t26781)
(.stop 47 t28648 t26782))
(.right false 721875000000000000000000000
(.stop 47 t28649 t26781)
(.stop 47 t28649 t26782))))))
(.left false 812500000000000000000000000
(.right false 618750000000000000000000000
(.left true 2720776367187500000000000000
(.left false 781250000000000000000000000
(.stop 47 t28651 t26677)
(.stop 47 t28652 t26677))
(.left false 781250000000000000000000000
(.stop 31 t28654 t26677)
(.stop 31 t28655 t26677)))
(.left true 2720776367187500000000000000
(.left false 781250000000000000000000000
(.stop 47 t28651 t26733)
(.right false 721875000000000000000000000
(.stop 47 t28652 t26781)
(.stop 47 t28652 t26782)))
(.left false 781250000000000000000000000
(.stop 47 t28654 t26733)
(.stop 47 t28655 t26733))))
(.right false 618750000000000000000000000
(.left true 2720776367187500000000000000
(.left false 843750000000000000000000000
(.stop 63 t28656 t26677)
(.left true 2616024169921875000000000000
(.stop 47 t28662 t26677)
(.stop 47 t28663 t26677)))
(.left false 843750000000000000000000000
(.stop 47 t28658 t26677)
(.left true 2827830810546875000000000000
(.stop 31 t28664 t26677)
(.stop 31 t28665 t26677))))
(.left true 2720776367187500000000000000
(.left false 843750000000000000000000000
(.right false 721875000000000000000000000
(.stop 47 t28656 t26781)
(.stop 47 t28656 t26782))
(.right false 721875000000000000000000000
(.stop 47 t28657 t26781)
(.stop 47 t28657 t26782)))
(.left false 843750000000000000000000000
(.right false 721875000000000000000000000
(.stop 31 t28658 t26781)
(.stop 47 t28658 t26782))
(.right false 721875000000000000000000000
(.stop 47 t28659 t26781)
(.stop 47 t28659 t26782))))))))
(.right false 412500000000000000000000000
(.left true 2513574218750000000000000000
(.left false 937500000000000000000000000
(.left true 2315581054687500000000000000
(.right false 206250000000000000000000000
(.left false 906250000000000000000000000
(.stop 47 t28666 t26672)
(.stop 47 t28667 t26672))
(.left false 906250000000000000000000000
(.stop 47 t28666 t26673)
(.stop 63 t28667 t26673)))
(.right false 206250000000000000000000000
(.left false 906250000000000000000000000
(.stop 47 t28668 t26672)
(.stop 47 t28669 t26672))
(.left false 906250000000000000000000000
(.left true 2413426513671875000000000000
(.stop 47 t28670 t26673)
(.stop 47 t28671 t26673))
(.left true 2413426513671875000000000000
(.stop 47 t28672 t26673)
(.stop 47 t28673 t26673)))))
(.left true 2315581054687500000000000000
(.right false 206250000000000000000000000
(.left false 968750000000000000000000000
(.stop 47 t28674 t26672)
(.stop 47 t28675 t26672))
(.left false 968750000000000000000000000
(.right false 309375000000000000000000000
(.stop 47 t28674 t26685)
(.stop 47 t28674 t26687))
(.right false 309375000000000000000000000
(.stop 47 t28675 t26685)
(.stop 47 t28675 t26687))))
(.right false 206250000000000000000000000
(.left false 968750000000000000000000000
(.left true 2413426513671875000000000000
(.stop 47 t28676 t26672)
(.stop 47 t28677 t26672))
(.left true 2413426513671875000000000000
(.stop 47 t28678 t26672)
(.stop 47 t28679 t26672)))
(.left false 968750000000000000000000000
(.left true 2413426513671875000000000000
(.stop 47 t28676 t26673)
(.stop 47 t28677 t26673))
(.left true 2413426513671875000000000000
(.stop 47 t28678 t26673)
(.stop 63 t28679 t26673))))))
(.left false 937500000000000000000000000
(.left true 2720776367187500000000000000
(.right false 206250000000000000000000000
(.left false 906250000000000000000000000
(.stop 47 t28680 t26672)
(.stop 63 t28681 t26672))
(.left false 906250000000000000000000000
(.left true 2616024169921875000000000000
(.stop 47 t28682 t26673)
(.stop 47 t28683 t26673))
(.left true 2616024169921875000000000000
(.stop 47 t28684 t26673)
(.stop 47 t28685 t26673))))
(.right false 206250000000000000000000000
(.left false 906250000000000000000000000
(.stop 47 t28686 t26672)
(.stop 63 t28687 t26672))
(.left false 906250000000000000000000000
(.left true 2827830810546875000000000000
(.stop 31 t28688 t26673)
(.stop 31 t28689 t26673))
(.left true 2827830810546875000000000000
(.stop 47 t28690 t26673)
(.stop 31 t28691 t26673)))))
(.left true 2720776367187500000000000000
(.right false 206250000000000000000000000
(.left false 968750000000000000000000000
(.left true 2616024169921875000000000000
(.stop 47 t28692 t26672)
(.stop 47 t28693 t26672))
(.left true 2616024169921875000000000000
(.stop 47 t28694 t26672)
(.stop 47 t28695 t26672)))
(.left false 968750000000000000000000000
(.left true 2616024169921875000000000000
(.stop 47 t28692 t26673)
(.stop 47 t28693 t26673))
(.left true 2616024169921875000000000000
(.stop 63 t28694 t26673)
(.stop 63 t28695 t26673))))
(.right false 206250000000000000000000000
(.left false 968750000000000000000000000
(.left true 2827830810546875000000000000
(.stop 47 t28696 t26672)
(.stop 31 t28697 t26672))
(.left true 2827830810546875000000000000
(.stop 47 t28698 t26672)
(.stop 47 t28699 t26672)))
(.left false 968750000000000000000000000
(.left true 2827830810546875000000000000
(.stop 47 t28696 t26673)
(.stop 47 t28697 t26673))
(.left true 2827830810546875000000000000
(.stop 47 t28698 t26673)
(.stop 47 t28699 t26673)))))))
(.left true 2513574218750000000000000000
(.right false 618750000000000000000000000
(.left false 937500000000000000000000000
(.left true 2315581054687500000000000000
(.left false 906250000000000000000000000
(.right false 515625000000000000000000000
(.stop 47 t28666 t26773)
(.stop 47 t28666 t26774))
(.right false 515625000000000000000000000
(.stop 47 t28667 t26773)
(.stop 47 t28667 t26774)))
(.left false 906250000000000000000000000
(.right false 515625000000000000000000000
(.stop 47 t28668 t26773)
(.stop 47 t28668 t26774))
(.right false 515625000000000000000000000
(.stop 63 t28669 t26773)
(.stop 63 t28669 t26774))))
(.left true 2315581054687500000000000000
(.left false 968750000000000000000000000
(.right false 515625000000000000000000000
(.stop 47 t28674 t26773)
(.stop 47 t28674 t26774))
(.right false 515625000000000000000000000
(.stop 47 t28675 t26773)
(.stop 63 t28675 t26774)))
(.left false 968750000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t28700 t26773)
(.left true 2413426513671875000000000000
(.stop 47 t28676 t26774)
(.stop 47 t28677 t26774)))
(.right false 515625000000000000000000000
(.left true 2413426513671875000000000000
(.stop 47 t28678 t26773)
(.stop 47 t28679 t26773))
(.left true 2413426513671875000000000000
(.stop 47 t28678 t26774)
(.stop 47 t28679 t26774))))))
(.left false 937500000000000000000000000
(.left true 2315581054687500000000000000
(.left false 906250000000000000000000000
(.right false 721875000000000000000000000
(.stop 47 t28666 t26781)
(.stop 47 t28666 t26782))
(.right false 721875000000000000000000000
(.stop 47 t28667 t26781)
(.stop 63 t28667 t26782)))
(.left false 906250000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28668 t26781)
(.stop 95 t28668 t26782))
(.right false 721875000000000000000000000
(.left true 2413426513671875000000000000
(.stop 47 t28672 t26781)
(.stop 47 t28673 t26781))
(.left true 2413426513671875000000000000
(.stop 47 t28672 t26782)
(.stop 47 t28673 t26782)))))
(.left true 2315581054687500000000000000
(.left false 968750000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28674 t26781)
(.stop 95 t28674 t26782))
(.right false 721875000000000000000000000
(.stop 63 t28675 t26781)
(.right true 213750000000000000000000000
(.stop 47 t28675 t26924)
(.stop 31 t28675 t26785))))
(.left false 968750000000000000000000000
(.right false 721875000000000000000000000
(.left true 2413426513671875000000000000
(.stop 47 t28676 t26781)
(.stop 47 t28677 t26781))
(.left true 2413426513671875000000000000
(.stop 47 t28676 t26782)
(.stop 47 t28677 t26782)))
(.right false 721875000000000000000000000
(.left true 2413426513671875000000000000
(.stop 47 t28678 t26781)
(.stop 47 t28679 t26781))
(.left true 2413426513671875000000000000
(.stop 47 t28678 t26782)
(.stop 63 t28679 t26782)))))))
(.left false 937500000000000000000000000
(.right false 618750000000000000000000000
(.left true 2720776367187500000000000000
(.left false 906250000000000000000000000
(.left true 2616024169921875000000000000
(.stop 47 t28682 t26677)
(.stop 47 t28683 t26677))
(.left true 2616024169921875000000000000
(.stop 63 t28684 t26677)
(.stop 63 t28685 t26677)))
(.left false 906250000000000000000000000
(.left true 2827830810546875000000000000
(.stop 47 t28688 t26677)
(.stop 31 t28689 t26677))
(.left true 2827830810546875000000000000
(.stop 47 t28690 t26677)
(.stop 47 t28691 t26677))))
(.left true 2720776367187500000000000000
(.left false 906250000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28680 t26781)
(.stop 95 t28680 t26782))
(.right false 721875000000000000000000000
(.left true 2616024169921875000000000000
(.stop 47 t28684 t26781)
(.stop 47 t28685 t26781))
(.left true 2616024169921875000000000000
(.stop 47 t28684 t26782)
(.stop 47 t28685 t26782))))
(.left false 906250000000000000000000000
(.left true 2827830810546875000000000000
(.stop 63 t28688 t26733)
(.stop 47 t28689 t26733))
(.left true 2827830810546875000000000000
(.right false 721875000000000000000000000
(.stop 47 t28690 t26781)
(.stop 47 t28690 t26782))
(.stop 63 t28691 t26733)))))
(.right false 618750000000000000000000000
(.left true 2720776367187500000000000000
(.left false 968750000000000000000000000
(.left true 2616024169921875000000000000
(.right false 515625000000000000000000000
(.stop 47 t28692 t26773)
(.stop 47 t28692 t26774))
(.right false 515625000000000000000000000
(.stop 47 t28693 t26773)
(.stop 47 t28693 t26774)))
(.left true 2616024169921875000000000000
(.right false 515625000000000000000000000
(.stop 47 t28694 t26773)
(.stop 47 t28694 t26774))
(.right false 515625000000000000000000000
(.stop 47 t28695 t26773)
(.stop 47 t28695 t26774))))
(.left false 968750000000000000000000000
(.left true 2827830810546875000000000000
(.stop 95 t28696 t26677)
(.stop 47 t28697 t26677))
(.left true 2827830810546875000000000000
(.right false 515625000000000000000000000
(.stop 47 t28698 t26773)
(.stop 47 t28698 t26774))
(.stop 95 t28699 t26677))))
(.left true 2720776367187500000000000000
(.left false 968750000000000000000000000
(.right false 721875000000000000000000000
(.left true 2616024169921875000000000000
(.stop 47 t28692 t26781)
(.stop 47 t28693 t26781))
(.left true 2616024169921875000000000000
(.stop 47 t28692 t26782)
(.stop 47 t28693 t26782)))
(.right false 721875000000000000000000000
(.left true 2616024169921875000000000000
(.stop 47 t28694 t26781)
(.stop 47 t28695 t26781))
(.left true 2616024169921875000000000000
(.stop 63 t28694 t26782)
(.stop 63 t28695 t26782))))
(.left false 968750000000000000000000000
(.left true 2827830810546875000000000000
(.right false 721875000000000000000000000
(.stop 47 t28696 t26781)
(.stop 47 t28696 t26782))
(.right false 721875000000000000000000000
(.stop 47 t28697 t26781)
(.stop 47 t28697 t26782)))
(.left true 2827830810546875000000000000
(.right false 721875000000000000000000000
(.stop 47 t28698 t26781)
(.stop 47 t28698 t26782))
(.right false 721875000000000000000000000
(.stop 47 t28699 t26781)
(.stop 47 t28699 t26782)))))))))))
(.left true 3894921875000000000000000000
(.left false 875000000000000000000000000
(.right false 412500000000000000000000000
(.left true 3397636718750000000000000000
(.left false 812500000000000000000000000
(.left true 3162807617187500000000000000
(.right false 206250000000000000000000000
(.stop 31 t28701 t26672)
(.stop 31 t28701 t26673))
(.right false 206250000000000000000000000
(.stop 23 t28702 t26672)
(.stop 31 t28702 t26673)))
(.left true 3162807617187500000000000000
(.right false 206250000000000000000000000
(.left false 843750000000000000000000000
(.stop 31 t28703 t26672)
(.stop 31 t28704 t26672))
(.left false 843750000000000000000000000
(.stop 31 t28703 t26673)
(.stop 31 t28704 t26673)))
(.right false 206250000000000000000000000
(.stop 31 t28705 t26672)
(.stop 31 t28705 t26673))))
(.left false 812500000000000000000000000
(.left true 3641674804687500000000000000
(.stop 23 t28706 t26729)
(.stop 23 t28707 t26729))
(.left true 3641674804687500000000000000
(.stop 31 t28708 t26729)
(.stop 23 t28709 t26729))))
(.left true 3397636718750000000000000000
(.left false 812500000000000000000000000
(.right false 618750000000000000000000000
(.left true 3162807617187500000000000000
(.stop 47 t28701 t26677)
(.stop 31 t28702 t26677))
(.left true 3162807617187500000000000000
(.left false 781250000000000000000000000
(.stop 31 t28710 t26733)
(.stop 31 t28711 t26733))
(.stop 31 t28702 t26733)))
(.right false 618750000000000000000000000
(.left true 3162807617187500000000000000
(.left false 843750000000000000000000000
(.stop 31 t28703 t26677)
(.stop 31 t28704 t26677))
(.stop 47 t28705 t26677))
(.left true 3162807617187500000000000000
(.left false 843750000000000000000000000
(.stop 31 t28703 t26733)
(.stop 47 t28704 t26733))
(.left false 843750000000000000000000000
(.stop 31 t28712 t26733)
(.stop 31 t28713 t26733)))))
(.left false 812500000000000000000000000
(.right false 618750000000000000000000000
(.left true 3641674804687500000000000000
(.stop 23 t28706 t26677)
(.stop 23 t28707 t26677))
(.left true 3641674804687500000000000000
(.stop 23 t28706 t26733)
(.stop 23 t28707 t26733)))
(.left true 3641674804687500000000000000
(.right false 618750000000000000000000000
(.stop 23 t28708 t26677)
(.stop 31 t28708 t26733))
(.right false 618750000000000000000000000
(.stop 23 t28709 t26677)
(.stop 23 t28709 t26733))))))
(.right false 412500000000000000000000000
(.left true 3397636718750000000000000000
(.left false 937500000000000000000000000
(.left true 3162807617187500000000000000
(.right false 206250000000000000000000000
(.left false 906250000000000000000000000
(.stop 31 t28714 t26672)
(.stop 31 t28715 t26672))
(.left false 906250000000000000000000000
(.stop 31 t28714 t26673)
(.stop 47 t28715 t26673)))
(.right false 206250000000000000000000000
(.left false 906250000000000000000000000
(.stop 31 t28716 t26672)
(.stop 31 t28717 t26672))
(.left false 906250000000000000000000000
(.stop 31 t28716 t26673)
(.stop 31 t28717 t26673))))
(.left true 3162807617187500000000000000
(.right false 206250000000000000000000000
(.left false 968750000000000000000000000
(.stop 47 t28718 t26672)
(.left true 3048846435546875000000000000
(.stop 31 t28719 t26672)
(.stop 31 t28720 t26672)))
(.left false 968750000000000000000000000
(.left true 3048846435546875000000000000
(.stop 31 t28721 t26673)
(.stop 31 t28722 t26673))
(.left true 3048846435546875000000000000
(.stop 31 t28719 t26673)
(.stop 31 t28720 t26673))))
(.left false 968750000000000000000000000
(.right false 206250000000000000000000000
(.stop 31 t28723 t26672)
(.stop 31 t28723 t26673))
(.right false 206250000000000000000000000
(.stop 31 t28724 t26672)
(.stop 31 t28724 t26673)))))
(.left false 937500000000000000000000000
(.left true 3641674804687500000000000000
(.left false 906250000000000000000000000
(.stop 31 t28725 t26729)
(.stop 31 t28726 t26729))
(.stop 31 t28727 t26729))
(.left true 3641674804687500000000000000
(.left false 968750000000000000000000000
(.stop 31 t28728 t26729)
(.stop 47 t28729 t26729))
(.left false 968750000000000000000000000
(.stop 23 t28730 t26729)
(.stop 23 t28731 t26729)))))
(.left true 3397636718750000000000000000
(.left false 937500000000000000000000000
(.right false 618750000000000000000000000
(.left true 3162807617187500000000000000
(.left false 906250000000000000000000000
(.stop 47 t28714 t26677)
(.left true 3048846435546875000000000000
(.stop 31 t28732 t26677)
(.stop 31 t28733 t26677)))
(.left false 906250000000000000000000000
(.stop 31 t28716 t26677)
(.stop 31 t28717 t26677)))
(.left true 3162807617187500000000000000
(.left false 906250000000000000000000000
(.left true 3048846435546875000000000000
(.stop 31 t28734 t26733)
(.stop 31 t28735 t26733))
(.left true 3048846435546875000000000000
(.stop 47 t28732 t26733)
(.stop 31 t28733 t26733)))
(.left false 906250000000000000000000000
(.stop 31 t28716 t26733)
(.stop 31 t28717 t26733))))
(.right false 618750000000000000000000000
(.left true 3162807617187500000000000000
(.left false 968750000000000000000000000
(.left true 3048846435546875000000000000
(.stop 47 t28721 t26677)
(.stop 31 t28722 t26677))
(.left true 3048846435546875000000000000
(.stop 47 t28719 t26677)
(.stop 31 t28720 t26677)))
(.left false 968750000000000000000000000
(.stop 31 t28723 t26677)
(.stop 47 t28724 t26677)))
(.left true 3162807617187500000000000000
(.left false 968750000000000000000000000
(.left true 3048846435546875000000000000
(.stop 47 t28721 t26733)
(.stop 47 t28722 t26733))
(.left true 3048846435546875000000000000
(.right false 721875000000000000000000000
(.stop 47 t28719 t26781)
(.stop 47 t28719 t26782))
(.stop 47 t28720 t26733)))
(.left false 968750000000000000000000000
(.stop 47 t28723 t26733)
(.left true 3279071044921875000000000000
(.stop 31 t28736 t26733)
(.stop 31 t28737 t26733))))))
(.left false 937500000000000000000000000
(.left true 3641674804687500000000000000
(.right false 618750000000000000000000000
(.stop 31 t28738 t26677)
(.stop 47 t28738 t26733))
(.right false 618750000000000000000000000
(.stop 23 t28727 t26677)
(.stop 23 t28727 t26733)))
(.left true 3641674804687500000000000000
(.right false 618750000000000000000000000
(.left false 968750000000000000000000000
(.stop 23 t28728 t26677)
(.stop 31 t28729 t26677))
(.left false 968750000000000000000000000
(.stop 31 t28728 t26733)
(.stop 31 t28729 t26733)))
(.right false 618750000000000000000000000
(.stop 31 t28739 t26677)
(.stop 47 t28739 t26733)))))))
(.left false 875000000000000000000000000
(.left true 4429042968750000000000000000
(.right false 412500000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t28740 t26729)
(.left true 4157377929687500000000000000
(.stop 23 t28741 t26729)
(.stop 23 t28742 t26729)))
(.left false 812500000000000000000000000
(.left true 4157377929687500000000000000
(.stop 23 t28743 t26804)
(.stop 23 t28744 t26804))
(.left true 4157377929687500000000000000
(.stop 31 t28741 t26804)
(.stop 23 t28742 t26804))))
(.right false 412500000000000000000000000
(.left false 812500000000000000000000000
(.stop 23 t28745 t26729)
(.stop 23 t28746 t26729))
(.left false 812500000000000000000000000
(.left true 4709916992187500000000000000
(.stop 15 t28747 t26804)
(.stop 15 t28748 t26804))
(.left true 4709916992187500000000000000
(.stop 23 t28749 t26804)
(.stop 15 t28750 t26804)))))
(.left true 4429042968750000000000000000
(.right false 412500000000000000000000000
(.left false 937500000000000000000000000
(.left true 4157377929687500000000000000
(.stop 23 t28751 t26729)
(.stop 23 t28752 t26729))
(.left true 4157377929687500000000000000
(.stop 23 t28753 t26729)
(.stop 23 t28754 t26729)))
(.left false 937500000000000000000000000
(.left true 4157377929687500000000000000
(.right false 618750000000000000000000000
(.stop 23 t28751 t26677)
(.stop 23 t28751 t26733))
(.stop 23 t28752 t26804))
(.left true 4157377929687500000000000000
(.right false 618750000000000000000000000
(.stop 23 t28753 t26677)
(.stop 23 t28753 t26733))
(.right false 618750000000000000000000000
(.stop 23 t28754 t26677)
(.stop 23 t28754 t26733)))))
(.left false 937500000000000000000000000
(.right false 412500000000000000000000000
(.left true 4709916992187500000000000000
(.stop 15 t28755 t26729)
(.stop 15 t28756 t26729))
(.left true 4709916992187500000000000000
(.stop 23 t28755 t26804)
(.stop 15 t28756 t26804)))
(.right false 412500000000000000000000000
(.left true 4709916992187500000000000000
(.stop 23 t28757 t26729)
(.stop 15 t28758 t26729))
(.left true 4709916992187500000000000000
(.stop 23 t28757 t26804)
(.stop 23 t28758 t26804)))))))))))

theorem tree01_ok : Route.test 92 359 51993542796367 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1463750000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t28214 t26704)
(.left false 125000000000000000000000000
(.stop 47 t28215 t26705)
(.stop 47 t28216 t26705)))
(.left true 948046875000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t28217 t26704)
(.left false 125000000000000000000000000
(.stop 47 t28218 t26705)
(.stop 47 t28219 t26705)))
(.left false 125000000000000000000000000
(.right false 206250000000000000000000000
(.stop 31 t28220 t26704)
(.stop 47 t28220 t26705))
(.right false 206250000000000000000000000
(.stop 47 t28759 t26704)
(.stop 47 t28759 t26705)))))
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t28362 t26704)
(.left false 375000000000000000000000000
(.stop 47 t28363 t26705)
(.stop 47 t28364 t26705)))
(.left true 948046875000000000000000000
(.left false 375000000000000000000000000
(.right false 206250000000000000000000000
(.stop 31 t28365 t26704)
(.stop 47 t28365 t26705))
(.right false 206250000000000000000000000
(.stop 47 t28366 t26704)
(.stop 47 t28366 t26705)))
(.left false 375000000000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t28760 t26704)
(.left true 1187480468750000000000000000
(.stop 31 t28367 t26705)
(.stop 31 t28368 t26705)))
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.stop 31 t28369 t26704)
(.stop 31 t28370 t26704))
(.left true 1187480468750000000000000000
(.stop 31 t28369 t26705)
(.stop 31 t28370 t26705)))))))
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t28223 t27315)
(.stop 63 t28224 t27315))
(.left true 358671875000000000000000000
(.stop 63 t28225 t27315)
(.right false 515625000000000000000000000
(.stop 47 t28226 t26708)
(.stop 47 t28226 t26709))))
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28223 t26715)
(.left false 62500000000000000000000000
(.stop 95 t28227 t26716)
(.stop 63 t28228 t26716)))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t28229 t26715)
(.stop 63 t28232 t26715))
(.left true 450761718750000000000000000
(.left false 62500000000000000000000000
(.stop 95 t28230 t26716)
(.stop 63 t28231 t26716))
(.left false 62500000000000000000000000
(.left true 510620117187500000000000000
(.stop 63 t28233 t26716)
(.right false 773437500000000000000000000
(.stop 47 t28234 t27334)
(.stop 63 t28234 t27335)))
(.left true 510620117187500000000000000
(.stop 63 t28237 t26716)
(.stop 63 t28238 t26716))))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28225 t26715)
(.left false 187500000000000000000000000
(.stop 63 t28239 t26716)
(.stop 63 t28240 t26716)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28241 t26715)
(.left false 187500000000000000000000000
(.stop 63 t28242 t26716)
(.stop 63 t28243 t26716)))
(.right false 721875000000000000000000000
(.stop 63 t28761 t26715)
(.left false 187500000000000000000000000
(.stop 63 t28244 t26716)
(.stop 63 t28245 t26716)))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.left true 745449218750000000000000000
(.stop 47 t28246 t27315)
(.stop 47 t28247 t27315))
(.left true 745449218750000000000000000
(.stop 47 t28248 t27315)
(.stop 47 t28249 t27315)))
(.left false 125000000000000000000000000
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 47 t28246 t26715)
(.left false 62500000000000000000000000
(.left true 657963867187500000000000000
(.right false 773437500000000000000000000
(.stop 47 t28250 t27334)
(.left false 31250000000000000000000000
(.stop 63 t28251 t27335)
(.stop 63 t28252 t27335)))
(.right false 773437500000000000000000000
(.stop 47 t28253 t27334)
(.left false 31250000000000000000000000
(.left true 700555419921875000000000000
(.stop 63 t28254 t27335)
(.right true 298750000000000000000000000
(.stop 63 t28255 t27383)
(.stop 47 t28255 t27384)))
(.left true 700555419921875000000000000
(.stop 63 t28256 t27335)
(.stop 63 t28257 t27335)))))
(.left true 657963867187500000000000000
(.right false 773437500000000000000000000
(.stop 47 t28258 t27334)
(.stop 63 t28258 t27335))
(.right false 773437500000000000000000000
(.stop 47 t28762 t27334)
(.left false 93750000000000000000000000
(.stop 63 t28259 t27335)
(.stop 63 t28260 t27335))))))
(.right false 721875000000000000000000000
(.stop 47 t28247 t26715)
(.left false 62500000000000000000000000
(.left true 842143554687500000000000000
(.right false 773437500000000000000000000
(.stop 47 t28263 t27334)
(.left false 31250000000000000000000000
(.left true 792645263671875000000000000
(.right true 298750000000000000000000000
(.left false 15625000000000000000000000
(.stop 95 t28264 t27383)
(.stop 63 t28265 t27383))
(.stop 47 t28266 t27384))
(.right true 298750000000000000000000000
(.left false 15625000000000000000000000
(.right false 799218750000000000000000000
(.stop 47 t28763 t28764)
(.stop 95 t28763 t28765))
(.stop 63 t28269 t27383))
(.stop 47 t28270 t27384)))
(.left true 792645263671875000000000000
(.stop 95 t28271 t27335)
(.right true 298750000000000000000000000
(.stop 63 t28272 t27383)
(.stop 47 t28272 t27384)))))
(.right false 773437500000000000000000000
(.stop 47 t28766 t27334)
(.left false 31250000000000000000000000
(.left true 893944091796875000000000000
(.right true 298750000000000000000000000
(.left false 15625000000000000000000000
(.left true 867756042480468750000000000
(.right false 799218750000000000000000000
(.stop 47 t28274 t28764)
(.stop 63 t28274 t28765))
(.right false 799218750000000000000000000
(.stop 47 t28275 t28764)
(.stop 63 t28275 t28765)))
(.stop 63 t28276 t27383))
(.stop 47 t28277 t27384))
(.right true 298750000000000000000000000
(.left true 920707702636718750000000000
(.left false 15625000000000000000000000
(.stop 63 t28278 t27383)
(.stop 63 t28279 t27383))
(.left false 15625000000000000000000000
(.stop 63 t28280 t27383)
(.stop 63 t28281 t27383)))
(.stop 47 t28282 t27384)))
(.left true 893944091796875000000000000
(.right true 298750000000000000000000000
(.stop 63 t28284 t27383)
(.stop 47 t28284 t27384))
(.right true 298750000000000000000000000
(.stop 63 t28285 t27383)
(.stop 47 t28285 t27384))))))
(.left true 842143554687500000000000000
(.right false 773437500000000000000000000
(.stop 47 t28767 t27334)
(.left false 93750000000000000000000000
(.left true 792645263671875000000000000
(.stop 63 t28287 t27335)
(.stop 63 t28288 t27335))
(.stop 63 t28289 t27335)))
(.right false 773437500000000000000000000
(.stop 47 t28768 t27334)
(.left false 93750000000000000000000000
(.left true 893944091796875000000000000
(.stop 63 t28291 t27335)
(.stop 63 t28292 t27335))
(.left true 893944091796875000000000000
(.stop 63 t28294 t27335)
(.stop 47 t28295 t27335))))))))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 47 t28248 t26715)
(.left false 187500000000000000000000000
(.left true 657963867187500000000000000
(.stop 63 t28297 t26716)
(.stop 63 t28298 t26716))
(.left true 657963867187500000000000000
(.stop 63 t28300 t26716)
(.stop 63 t28301 t26716))))
(.right false 721875000000000000000000000
(.stop 63 t28249 t26715)
(.left false 187500000000000000000000000
(.left true 842143554687500000000000000
(.right false 773437500000000000000000000
(.stop 47 t28769 t27334)
(.stop 95 t28769 t27335))
(.right false 773437500000000000000000000
(.stop 47 t28770 t27334)
(.left false 156250000000000000000000000
(.stop 63 t28305 t27335)
(.stop 47 t28306 t27335))))
(.left true 842143554687500000000000000
(.stop 63 t28308 t26716)
(.left false 218750000000000000000000000
(.stop 63 t28771 t26716)
(.stop 47 t28772 t26716))))))))
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t28310 t27315)
(.stop 47 t28311 t27315))
(.left true 1187480468750000000000000000
(.stop 47 t28221 t27315)
(.stop 47 t28222 t27315)))
(.left false 125000000000000000000000000
(.left true 1187480468750000000000000000
(.right false 721875000000000000000000000
(.stop 47 t28310 t26715)
(.left false 62500000000000000000000000
(.left true 1063159179687500000000000000
(.right false 773437500000000000000000000
(.stop 47 t28322 t27334)
(.left false 31250000000000000000000000
(.left true 1004451904296875000000000000
(.right true 298750000000000000000000000
(.left true 975961608886718750000000000
(.stop 63 t28315 t27383)
(.stop 63 t28316 t27383))
(.stop 47 t28314 t27384))
(.stop 63 t28317 t27335))
(.left true 1004451904296875000000000000
(.right true 298750000000000000000000000
(.stop 63 t28318 t27383)
(.stop 47 t28318 t27384))
(.stop 63 t28321 t27335))))
(.right false 773437500000000000000000000
(.stop 47 t28326 t27334)
(.left true 1124168701171875000000000000
(.left false 31250000000000000000000000
(.stop 47 t28323 t27335)
(.stop 47 t28324 t27335))
(.stop 47 t28325 t27335))))
(.left true 1063159179687500000000000000
(.right false 773437500000000000000000000
(.stop 47 t28331 t27334)
(.left false 93750000000000000000000000
(.left true 1004451904296875000000000000
(.stop 63 t28327 t27335)
(.stop 47 t28328 t27335))
(.left true 1004451904296875000000000000
(.stop 47 t28329 t27335)
(.stop 47 t28330 t27335))))
(.left false 93750000000000000000000000
(.right false 773437500000000000000000000
(.stop 47 t28773 t27334)
(.stop 63 t28773 t27335))
(.right false 773437500000000000000000000
(.stop 47 t28774 t27334)
(.stop 47 t28774 t27335))))))
(.right false 721875000000000000000000000
(.stop 47 t28311 t26715)
(.left false 62500000000000000000000000
(.left true 1321010742187500000000000000
(.left true 1253094482421875000000000000
(.stop 47 t28775 t26716)
(.stop 47 t28776 t26716))
(.stop 47 t28339 t26716))
(.left true 1321010742187500000000000000
(.left true 1253094482421875000000000000
(.stop 47 t28777 t26716)
(.stop 47 t28778 t26716))
(.stop 47 t28342 t26716)))))
(.left true 1187480468750000000000000000
(.right false 721875000000000000000000000
(.stop 47 t28221 t26715)
(.left false 187500000000000000000000000
(.left true 1063159179687500000000000000
(.left false 156250000000000000000000000
(.right false 773437500000000000000000000
(.stop 47 t28779 t27334)
(.stop 63 t28779 t27335))
(.stop 63 t28346 t26716))
(.left false 156250000000000000000000000
(.right false 773437500000000000000000000
(.stop 47 t28780 t27334)
(.stop 47 t28780 t27335))
(.stop 63 t28350 t26716)))
(.left true 1063159179687500000000000000
(.left false 218750000000000000000000000
(.stop 47 t28781 t26716)
(.stop 47 t28782 t26716))
(.left false 218750000000000000000000000
(.stop 47 t28354 t26716)
(.stop 47 t28355 t26716)))))
(.left false 187500000000000000000000000
(.right false 721875000000000000000000000
(.stop 47 t28357 t26715)
(.left true 1321010742187500000000000000
(.stop 63 t28358 t26716)
(.stop 47 t28359 t26716)))
(.right false 721875000000000000000000000
(.stop 47 t28783 t26715)
(.left true 1321010742187500000000000000
(.stop 47 t28360 t26716)
(.stop 47 t28361 t26716)))))))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t28371 t27315)
(.right false 515625000000000000000000000
(.stop 47 t28372 t26708)
(.stop 63 t28372 t26709)))
(.left true 358671875000000000000000000
(.stop 63 t28373 t27315)
(.right false 515625000000000000000000000
(.stop 47 t28374 t26708)
(.stop 63 t28374 t26709))))
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.left false 312500000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28375 t26715)
(.stop 95 t28375 t26716))
(.right false 721875000000000000000000000
(.stop 63 t28376 t26715)
(.stop 95 t28376 t26716)))
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.stop 127 t28377 t26711)
(.right false 721875000000000000000000000
(.stop 47 t28378 t26715)
(.stop 63 t28378 t26716)))
(.left true 450761718750000000000000000
(.stop 95 t28379 t26711)
(.stop 127 t28380 t26711))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28373 t26715)
(.stop 159 t28373 t26716))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28784 t26715)
(.stop 127 t28784 t26716))
(.right false 721875000000000000000000000
(.stop 63 t28785 t26715)
(.stop 95 t28785 t26716))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.stop 47 t28387 t27315)
(.stop 47 t28388 t27315))
(.left true 745449218750000000000000000
(.stop 47 t28389 t27315)
(.stop 47 t28390 t27315)))
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.left false 312500000000000000000000000
(.right false 721875000000000000000000000
(.stop 47 t28391 t26715)
(.stop 63 t28391 t26716))
(.right false 721875000000000000000000000
(.stop 47 t28392 t26715)
(.stop 63 t28392 t26716)))
(.left false 312500000000000000000000000
(.right false 721875000000000000000000000
(.stop 47 t28393 t26715)
(.left true 842143554687500000000000000
(.stop 63 t28394 t26716)
(.stop 63 t28395 t26716)))
(.right false 721875000000000000000000000
(.stop 47 t28396 t26715)
(.stop 95 t28396 t26716))))
(.left true 745449218750000000000000000
(.left false 437500000000000000000000000
(.right false 721875000000000000000000000
(.stop 47 t28397 t26715)
(.stop 63 t28397 t26716))
(.stop 95 t28398 t26711))
(.left false 437500000000000000000000000
(.right false 721875000000000000000000000
(.stop 47 t28399 t26715)
(.stop 63 t28399 t26716))
(.right false 721875000000000000000000000
(.stop 47 t28400 t26715)
(.stop 63 t28400 t26716))))))
(.left false 375000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t28367 t27315)
(.stop 47 t28368 t27315))
(.left true 1187480468750000000000000000
(.left false 312500000000000000000000000
(.right false 721875000000000000000000000
(.stop 47 t28401 t26715)
(.left true 1063159179687500000000000000
(.stop 63 t28402 t26716)
(.stop 47 t28403 t26716)))
(.right false 721875000000000000000000000
(.stop 47 t28404 t26715)
(.left true 1063159179687500000000000000
(.stop 47 t28405 t26716)
(.stop 47 t28406 t26716))))
(.left false 312500000000000000000000000
(.right false 721875000000000000000000000
(.stop 47 t28786 t26715)
(.left true 1321010742187500000000000000
(.stop 47 t28407 t26716)
(.stop 47 t28408 t26716)))
(.right false 721875000000000000000000000
(.stop 47 t28787 t26715)
(.left true 1321010742187500000000000000
(.stop 47 t28409 t26716)
(.stop 47 t28410 t26716))))))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t28369 t27315)
(.stop 47 t28370 t27315))
(.left true 1187480468750000000000000000
(.left false 437500000000000000000000000
(.right false 721875000000000000000000000
(.stop 47 t28411 t26715)
(.stop 95 t28411 t26716))
(.right false 721875000000000000000000000
(.stop 47 t28412 t26715)
(.stop 63 t28412 t26716)))
(.left false 437500000000000000000000000
(.right false 721875000000000000000000000
(.stop 47 t28788 t26715)
(.left true 1321010742187500000000000000
(.stop 47 t28415 t26716)
(.stop 47 t28416 t26716)))
(.right false 721875000000000000000000000
(.stop 47 t28789 t26715)
(.stop 47 t28789 t26716))))))))))
(.left true 2937187500000000000000000000
(.left false 250000000000000000000000000
(.right false 412500000000000000000000000
(.left true 2126796875000000000000000000
(.left false 125000000000000000000000000
(.left true 1776855468750000000000000000
(.stop 31 t28419 t27312)
(.stop 31 t28420 t27312))
(.left true 1776855468750000000000000000
(.stop 31 t28421 t27312)
(.stop 31 t28422 t27312)))
(.left false 125000000000000000000000000
(.left true 2513574218750000000000000000
(.stop 31 t28423 t27312)
(.stop 31 t28424 t27312))
(.left true 2513574218750000000000000000
(.stop 31 t28425 t27312)
(.stop 31 t28426 t27312))))
(.left true 2126796875000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.left true 1776855468750000000000000000
(.stop 31 t28419 t27315)
(.stop 31 t28420 t27315))
(.left true 1776855468750000000000000000
(.stop 31 t28421 t27315)
(.stop 31 t28422 t27315)))
(.left false 125000000000000000000000000
(.left true 1776855468750000000000000000
(.right false 721875000000000000000000000
(.stop 47 t28419 t26715)
(.left false 62500000000000000000000000
(.stop 47 t28790 t26716)
(.stop 47 t28791 t26716)))
(.stop 47 t28420 t26711))
(.left true 1776855468750000000000000000
(.left false 187500000000000000000000000
(.right false 721875000000000000000000000
(.stop 31 t28792 t26715)
(.stop 47 t28792 t26716))
(.left true 1615698242187500000000000000
(.stop 47 t28435 t26711)
(.stop 31 t28436 t26711)))
(.left false 187500000000000000000000000
(.stop 31 t28437 t26711)
(.stop 31 t28438 t26711)))))
(.left false 125000000000000000000000000
(.right false 618750000000000000000000000
(.left true 2513574218750000000000000000
(.stop 23 t28423 t27315)
(.stop 23 t28424 t27315))
(.left true 2513574218750000000000000000
(.stop 31 t28423 t26711)
(.stop 23 t28424 t26711)))
(.left true 2513574218750000000000000000
(.right false 618750000000000000000000000
(.stop 23 t28425 t27315)
(.stop 31 t28425 t26711))
(.stop 31 t28426 t27322)))))
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left false 375000000000000000000000000
(.left true 1776855468750000000000000000
(.stop 47 t28439 t27312)
(.right false 206250000000000000000000000
(.stop 31 t28440 t26704)
(.stop 31 t28440 t26705)))
(.left true 1776855468750000000000000000
(.right false 206250000000000000000000000
(.stop 31 t28441 t26704)
(.stop 31 t28441 t26705))
(.right false 206250000000000000000000000
(.stop 47 t28442 t26704)
(.stop 31 t28442 t26705))))
(.left false 375000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1776855468750000000000000000
(.stop 47 t28439 t27315)
(.stop 31 t28440 t27315))
(.left true 1776855468750000000000000000
(.left false 312500000000000000000000000
(.left true 1615698242187500000000000000
(.stop 47 t28445 t26711)
(.stop 31 t28446 t26711))
(.left true 1615698242187500000000000000
(.stop 47 t28447 t26711)
(.stop 31 t28448 t26711)))
(.left false 312500000000000000000000000
(.stop 31 t28449 t26711)
(.stop 31 t28450 t26711))))
(.right false 618750000000000000000000000
(.left true 1776855468750000000000000000
(.stop 47 t28441 t27315)
(.stop 31 t28442 t27315))
(.left true 1776855468750000000000000000
(.left false 437500000000000000000000000
(.left true 1615698242187500000000000000
(.stop 47 t28451 t26711)
(.stop 31 t28452 t26711))
(.left true 1615698242187500000000000000
(.stop 47 t28453 t26711)
(.stop 31 t28454 t26711)))
(.left false 437500000000000000000000000
(.stop 31 t28443 t26711)
(.stop 31 t28444 t26711))))))
(.right false 412500000000000000000000000
(.left false 375000000000000000000000000
(.left true 2513574218750000000000000000
(.right false 206250000000000000000000000
(.stop 31 t28455 t26704)
(.stop 23 t28455 t26705))
(.right false 206250000000000000000000000
(.stop 31 t28463 t26704)
(.stop 23 t28463 t26705)))
(.left true 2513574218750000000000000000
(.right false 206250000000000000000000000
(.left false 437500000000000000000000000
(.stop 31 t28458 t26704)
(.stop 31 t28459 t26704))
(.stop 31 t28793 t26705))
(.left false 437500000000000000000000000
(.stop 47 t28460 t27312)
(.left true 2720776367187500000000000000
(.stop 31 t28461 t27312)
(.stop 23 t28462 t27312)))))
(.left false 375000000000000000000000000
(.left true 2513574218750000000000000000
(.right false 618750000000000000000000000
(.stop 23 t28455 t27315)
(.stop 31 t28455 t26711))
(.right false 618750000000000000000000000
(.stop 23 t28463 t27315)
(.stop 23 t28463 t26711)))
(.left true 2513574218750000000000000000
(.right false 618750000000000000000000000
(.stop 31 t28793 t27315)
(.stop 31 t28793 t26711))
(.right false 618750000000000000000000000
(.stop 23 t28794 t27315)
(.stop 23 t28794 t26711)))))))
(.left false 250000000000000000000000000
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.left false 125000000000000000000000000
(.left true 3397636718750000000000000000
(.stop 23 t28465 t27312)
(.stop 23 t28466 t27312))
(.left true 3397636718750000000000000000
(.stop 23 t28467 t27312)
(.stop 23 t28468 t27312)))
(.left false 125000000000000000000000000
(.left true 3397636718750000000000000000
(.stop 23 t28465 t27322)
(.stop 23 t28466 t27322))
(.left true 3397636718750000000000000000
(.stop 23 t28467 t27322)
(.stop 23 t28468 t27322))))
(.right false 412500000000000000000000000
(.left false 125000000000000000000000000
(.left true 4429042968750000000000000000
(.stop 23 t28469 t27312)
(.stop 23 t28470 t27312))
(.left true 4429042968750000000000000000
(.stop 23 t28471 t27312)
(.stop 23 t28472 t27312)))
(.left false 125000000000000000000000000
(.stop 23 t28795 t27322)
(.left true 4429042968750000000000000000
(.stop 23 t28471 t27322)
(.stop 15 t28472 t27322)))))
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.left false 375000000000000000000000000
(.left true 3397636718750000000000000000
(.left false 312500000000000000000000000
(.stop 23 t28473 t27312)
(.stop 23 t28474 t27312))
(.stop 23 t28475 t27312))
(.left true 3397636718750000000000000000
(.left false 437500000000000000000000000
(.stop 23 t28476 t27312)
(.stop 31 t28477 t27312))
(.left false 437500000000000000000000000
(.stop 23 t28478 t27312)
(.stop 23 t28479 t27312))))
(.left false 375000000000000000000000000
(.left true 3397636718750000000000000000
(.stop 23 t28480 t27322)
(.stop 23 t28475 t27322))
(.left true 3397636718750000000000000000
(.stop 31 t28796 t27322)
(.stop 23 t28481 t27322))))
(.left false 375000000000000000000000000
(.right false 412500000000000000000000000
(.left true 4429042968750000000000000000
(.stop 23 t28482 t27312)
(.stop 23 t28483 t27312))
(.left true 4429042968750000000000000000
(.stop 23 t28482 t27322)
(.stop 15 t28483 t27322)))
(.right false 412500000000000000000000000
(.left true 4429042968750000000000000000
(.stop 23 t28484 t27312)
(.stop 23 t28485 t27312))
(.left true 4429042968750000000000000000
(.stop 23 t28484 t27322)
(.stop 15 t28485 t27322))))))))
(.left true 1463750000000000000000000000
(.left false 750000000000000000000000000
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t28486 t26704)
(.left false 625000000000000000000000000
(.stop 63 t28487 t26705)
(.stop 63 t28488 t26705)))
(.left true 948046875000000000000000000
(.left false 625000000000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t28489 t26704)
(.stop 63 t28489 t26705))
(.right false 206250000000000000000000000
(.stop 47 t28492 t26704)
(.stop 63 t28492 t26705)))
(.left false 625000000000000000000000000
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.stop 31 t28493 t26704)
(.stop 31 t28494 t26704))
(.left true 1187480468750000000000000000
(.stop 47 t28493 t26705)
(.stop 47 t28494 t26705)))
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.stop 31 t28495 t26704)
(.stop 47 t28496 t26704))
(.left true 1187480468750000000000000000
(.stop 47 t28495 t26705)
(.stop 47 t28496 t26705))))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t28487 t26708)
(.stop 95 t28487 t26709))
(.right false 515625000000000000000000000
(.stop 63 t28488 t26708)
(.stop 95 t28488 t26709)))
(.left false 625000000000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t28497 t26715)
(.stop 159 t28497 t26716))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28501 t26715)
(.stop 127 t28501 t26716))
(.right false 721875000000000000000000000
(.stop 63 t28502 t26715)
(.stop 95 t28502 t26716))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t28499 t26715)
(.stop 159 t28499 t26716))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28503 t26715)
(.stop 127 t28503 t26716))
(.right false 721875000000000000000000000
(.stop 63 t28504 t26715)
(.stop 95 t28504 t26716))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.stop 63 t28490 t27315)
(.stop 63 t28491 t27315))
(.left true 745449218750000000000000000
(.stop 63 t28505 t27315)
(.stop 63 t28506 t27315)))
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28490 t26715)
(.stop 95 t28490 t26716))
(.left false 562500000000000000000000000
(.stop 95 t28509 t26711)
(.stop 95 t28510 t26711)))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28505 t26715)
(.stop 95 t28505 t26716))
(.right false 721875000000000000000000000
(.stop 63 t28506 t26715)
(.stop 95 t28506 t26716)))))
(.left false 625000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 63 t28493 t27315)
(.stop 63 t28494 t27315))
(.left true 1187480468750000000000000000
(.left false 562500000000000000000000000
(.right false 721875000000000000000000000
(.stop 47 t28513 t26715)
(.stop 63 t28513 t26716))
(.stop 95 t28514 t26711))
(.left false 562500000000000000000000000
(.left true 1321010742187500000000000000
(.stop 47 t28517 t26711)
(.stop 47 t28518 t26711))
(.stop 63 t28516 t26711))))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 63 t28495 t27315)
(.stop 95 t28496 t27315))
(.left true 1187480468750000000000000000
(.left false 687500000000000000000000000
(.stop 63 t28523 t26711)
(.stop 63 t28524 t26711))
(.left false 687500000000000000000000000
(.stop 63 t28521 t26711)
(.stop 63 t28522 t26711))))))))
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t28527 t26704)
(.right false 309375000000000000000000000
(.stop 47 t28527 t26706)
(.stop 95 t28527 t26707)))
(.left true 948046875000000000000000000
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.stop 47 t28530 t26704)
(.stop 47 t28531 t26704))
(.left false 875000000000000000000000000
(.right false 309375000000000000000000000
(.stop 47 t28530 t26706)
(.stop 47 t28530 t26707))
(.right false 309375000000000000000000000
(.stop 47 t28531 t26706)
(.stop 47 t28531 t26707))))
(.left false 875000000000000000000000000
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t28532 t26704)
(.stop 47 t28533 t26704))
(.left true 1187480468750000000000000000
(.stop 47 t28532 t26705)
(.stop 47 t28533 t26705)))
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t28534 t26704)
(.stop 47 t28535 t26704))
(.left true 1187480468750000000000000000
(.stop 47 t28534 t26705)
(.stop 63 t28535 t26705))))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.right false 515625000000000000000000000
(.left false 875000000000000000000000000
(.stop 63 t28528 t26708)
(.stop 63 t28529 t26708))
(.left false 875000000000000000000000000
(.stop 95 t28528 t26709)
(.stop 95 t28529 t26709)))
(.left false 875000000000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t28536 t26715)
(.stop 159 t28536 t26716))
(.right false 721875000000000000000000000
(.stop 127 t28537 t26715)
(.left true 450761718750000000000000000
(.stop 127 t28540 t26716)
(.stop 127 t28541 t26716))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t28538 t26715)
(.stop 159 t28538 t26716))
(.right false 721875000000000000000000000
(.stop 127 t28539 t26715)
(.left true 450761718750000000000000000
(.stop 127 t28542 t26716)
(.stop 127 t28543 t26716))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 875000000000000000000000000
(.left true 745449218750000000000000000
(.stop 63 t28544 t27315)
(.stop 63 t28545 t27315))
(.right false 515625000000000000000000000
(.stop 63 t28531 t26708)
(.stop 95 t28531 t26709)))
(.left false 875000000000000000000000000
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28544 t26715)
(.stop 95 t28544 t26716))
(.stop 95 t28545 t26711))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 63 t28546 t26715)
(.stop 95 t28546 t26716))
(.stop 95 t28547 t26711))))
(.right false 618750000000000000000000000
(.left false 875000000000000000000000000
(.left true 1187480468750000000000000000
(.stop 63 t28532 t27315)
(.stop 95 t28533 t27315))
(.left true 1187480468750000000000000000
(.stop 63 t28534 t27315)
(.stop 95 t28535 t27315)))
(.left false 875000000000000000000000000
(.left true 1187480468750000000000000000
(.stop 127 t28532 t26711)
(.left false 812500000000000000000000000
(.stop 63 t28548 t26711)
(.stop 63 t28549 t26711)))
(.left true 1187480468750000000000000000
(.stop 95 t28534 t26711)
(.stop 127 t28535 t26711))))))))
(.left false 750000000000000000000000000
(.left true 2937187500000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left false 625000000000000000000000000
(.left true 1776855468750000000000000000
(.right false 206250000000000000000000000
(.stop 47 t28554 t26704)
(.stop 47 t28554 t26705))
(.right false 206250000000000000000000000
(.left false 562500000000000000000000000
(.stop 31 t28555 t26704)
(.stop 47 t28556 t26704))
(.stop 47 t28797 t26705)))
(.left true 1776855468750000000000000000
(.right false 206250000000000000000000000
(.stop 63 t28557 t26704)
(.stop 47 t28557 t26705))
(.right false 206250000000000000000000000
(.left false 687500000000000000000000000
(.stop 47 t28560 t26704)
(.left true 1947221679687500000000000000
(.stop 31 t28563 t26704)
(.stop 31 t28564 t26704)))
(.left false 687500000000000000000000000
(.stop 31 t28560 t26705)
(.stop 47 t28798 t26705)))))
(.left false 625000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1776855468750000000000000000
(.stop 63 t28554 t27315)
(.stop 47 t28797 t27315))
(.left true 1776855468750000000000000000
(.left false 562500000000000000000000000
(.left true 1615698242187500000000000000
(.stop 47 t28567 t26711)
(.stop 47 t28568 t26711))
(.stop 63 t28566 t26711))
(.left false 562500000000000000000000000
(.stop 47 t28555 t26711)
(.stop 47 t28556 t26711))))
(.right false 618750000000000000000000000
(.left true 1776855468750000000000000000
(.stop 95 t28557 t27315)
(.left false 687500000000000000000000000
(.stop 31 t28560 t27315)
(.stop 31 t28798 t27315)))
(.left true 1776855468750000000000000000
(.left false 687500000000000000000000000
(.stop 47 t28558 t26711)
(.stop 47 t28559 t26711))
(.left false 687500000000000000000000000
(.stop 47 t28560 t26711)
(.stop 47 t28798 t26711))))))
(.right false 412500000000000000000000000
(.left false 625000000000000000000000000
(.left true 2513574218750000000000000000
(.left false 562500000000000000000000000
(.right false 206250000000000000000000000
(.stop 31 t28573 t26704)
(.stop 31 t28573 t26705))
(.right false 206250000000000000000000000
(.stop 47 t28799 t26704)
(.stop 31 t28799 t26705)))
(.left false 562500000000000000000000000
(.left true 2720776367187500000000000000
(.stop 31 t28576 t27312)
(.stop 31 t28577 t27312))
(.left true 2720776367187500000000000000
(.right false 206250000000000000000000000
(.stop 31 t28578 t26704)
(.stop 23 t28578 t26705))
(.stop 31 t28579 t27312))))
(.left true 2513574218750000000000000000
(.left false 687500000000000000000000000
(.right false 206250000000000000000000000
(.left true 2315581054687500000000000000
(.stop 31 t28582 t26704)
(.stop 31 t28583 t26704))
(.stop 31 t28800 t26705))
(.right false 206250000000000000000000000
(.left true 2315581054687500000000000000
(.stop 47 t28584 t26704)
(.stop 47 t28585 t26704))
(.stop 31 t28801 t26705)))
(.left false 687500000000000000000000000
(.left true 2720776367187500000000000000
(.right false 206250000000000000000000000
(.stop 31 t28586 t26704)
(.stop 23 t28586 t26705))
(.right false 206250000000000000000000000
(.stop 31 t28587 t26704)
(.stop 23 t28587 t26705)))
(.left true 2720776367187500000000000000
(.right false 206250000000000000000000000
(.stop 31 t28588 t26704)
(.stop 23 t28588 t26705))
(.right false 206250000000000000000000000
(.stop 31 t28589 t26704)
(.stop 23 t28589 t26705))))))
(.left false 625000000000000000000000000
(.left true 2513574218750000000000000000
(.right false 618750000000000000000000000
(.stop 47 t28802 t27315)
(.stop 31 t28802 t26711))
(.right false 618750000000000000000000000
(.stop 31 t28803 t27315)
(.stop 23 t28803 t26711)))
(.left true 2513574218750000000000000000
(.right false 618750000000000000000000000
(.left false 687500000000000000000000000
(.stop 31 t28800 t27315)
(.stop 31 t28801 t27315))
(.stop 47 t28804 t26711))
(.right false 618750000000000000000000000
(.left false 687500000000000000000000000
(.stop 23 t28805 t27315)
(.stop 23 t28806 t27315))
(.stop 31 t28807 t26711))))))
(.left true 3894921875000000000000000000
(.left false 625000000000000000000000000
(.right false 412500000000000000000000000
(.left true 3397636718750000000000000000
(.left false 562500000000000000000000000
(.left true 3162807617187500000000000000
(.stop 23 t28592 t27312)
(.stop 23 t28593 t27312))
(.left true 3162807617187500000000000000
(.stop 31 t28594 t27312)
(.stop 23 t28595 t27312)))
(.left false 562500000000000000000000000
(.stop 23 t28596 t27312)
(.stop 31 t28597 t27312)))
(.left true 3397636718750000000000000000
(.right false 618750000000000000000000000
(.stop 23 t28808 t27315)
(.stop 23 t28808 t26711))
(.stop 23 t28809 t27322)))
(.right false 412500000000000000000000000
(.left true 3397636718750000000000000000
(.left false 687500000000000000000000000
(.left true 3162807617187500000000000000
(.stop 31 t28599 t27312)
(.stop 23 t28600 t27312))
(.left true 3162807617187500000000000000
(.right false 206250000000000000000000000
(.stop 31 t28601 t26704)
(.stop 23 t28601 t26705))
(.stop 31 t28602 t27312)))
(.left false 687500000000000000000000000
(.left true 3641674804687500000000000000
(.stop 23 t28603 t27312)
(.stop 23 t28604 t27312))
(.left true 3641674804687500000000000000
(.stop 23 t28605 t27312)
(.stop 23 t28606 t27312))))
(.left true 3397636718750000000000000000
(.right false 618750000000000000000000000
(.stop 31 t28810 t27315)
(.stop 23 t28810 t26711))
(.left false 687500000000000000000000000
(.stop 23 t28607 t27322)
(.stop 23 t28811 t27322)))))
(.left false 625000000000000000000000000
(.right false 412500000000000000000000000
(.left true 4429042968750000000000000000
(.left false 562500000000000000000000000
(.stop 23 t28608 t27312)
(.stop 23 t28609 t27312))
(.stop 23 t28610 t27312))
(.left true 4429042968750000000000000000
(.stop 23 t28812 t27322)
(.stop 15 t28610 t27322)))
(.right false 412500000000000000000000000
(.left true 4429042968750000000000000000
(.left false 687500000000000000000000000
(.stop 23 t28613 t27312)
(.stop 23 t28614 t27312))
(.left false 687500000000000000000000000
(.stop 15 t28619 t27312)
(.stop 23 t28620 t27312)))
(.left true 4429042968750000000000000000
(.stop 23 t28813 t27322)
(.stop 15 t28814 t27322))))))
(.left true 2937187500000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left false 875000000000000000000000000
(.left true 1776855468750000000000000000
(.right false 206250000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t28621 t26704)
(.stop 47 t28622 t26704))
(.left false 812500000000000000000000000
(.stop 47 t28621 t26705)
(.stop 47 t28622 t26705)))
(.right false 206250000000000000000000000
(.left false 812500000000000000000000000
(.left true 1947221679687500000000000000
(.stop 31 t28623 t26704)
(.stop 47 t28624 t26704))
(.left true 1947221679687500000000000000
(.stop 47 t28625 t26704)
(.stop 47 t28626 t26704)))
(.left false 812500000000000000000000000
(.stop 47 t28815 t26705)
(.stop 47 t28816 t26705))))
(.left true 1776855468750000000000000000
(.right false 206250000000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t28627 t26704)
(.stop 47 t28628 t26704))
(.left false 937500000000000000000000000
(.stop 47 t28627 t26705)
(.stop 47 t28628 t26705)))
(.left false 937500000000000000000000000
(.right false 206250000000000000000000000
(.left true 1947221679687500000000000000
(.stop 47 t28629 t26704)
(.stop 47 t28630 t26704))
(.left true 1947221679687500000000000000
(.stop 47 t28629 t26705)
(.stop 47 t28630 t26705)))
(.right false 206250000000000000000000000
(.left true 1947221679687500000000000000
(.stop 47 t28631 t26704)
(.stop 47 t28632 t26704))
(.left true 1947221679687500000000000000
(.stop 47 t28631 t26705)
(.stop 47 t28632 t26705))))))
(.left false 875000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1776855468750000000000000000
(.left false 812500000000000000000000000
(.stop 47 t28621 t27315)
(.stop 47 t28622 t27315))
(.left false 812500000000000000000000000
(.stop 47 t28815 t27315)
(.stop 47 t28816 t27315)))
(.left true 1776855468750000000000000000
(.left false 812500000000000000000000000
(.stop 47 t28621 t26711)
(.stop 47 t28622 t26711))
(.left false 812500000000000000000000000
(.stop 47 t28815 t26711)
(.stop 47 t28816 t26711))))
(.right false 618750000000000000000000000
(.left true 1776855468750000000000000000
(.left false 937500000000000000000000000
(.stop 47 t28627 t27315)
(.stop 47 t28628 t27315))
(.left false 937500000000000000000000000
(.stop 47 t28817 t27315)
(.stop 47 t28818 t27315)))
(.left true 1776855468750000000000000000
(.left false 937500000000000000000000000
(.stop 47 t28627 t26711)
(.stop 47 t28628 t26711))
(.left false 937500000000000000000000000
(.stop 47 t28817 t26711)
(.stop 47 t28818 t26711))))))
(.left false 875000000000000000000000000
(.right false 412500000000000000000000000
(.left true 2513574218750000000000000000
(.left false 812500000000000000000000000
(.right false 206250000000000000000000000
(.left true 2315581054687500000000000000
(.stop 47 t28641 t26704)
(.stop 47 t28642 t26704))
(.stop 47 t28819 t26705))
(.right false 206250000000000000000000000
(.left true 2315581054687500000000000000
(.left false 843750000000000000000000000
(.stop 47 t28646 t26704)
(.stop 47 t28647 t26704))
(.left false 843750000000000000000000000
(.stop 47 t28648 t26704)
(.stop 47 t28649 t26704)))
(.left true 2315581054687500000000000000
(.stop 31 t28645 t26705)
(.stop 31 t28820 t26705))))
(.left false 812500000000000000000000000
(.left true 2720776367187500000000000000
(.right false 206250000000000000000000000
(.left false 781250000000000000000000000
(.stop 31 t28651 t26704)
(.stop 31 t28652 t26704))
(.stop 31 t28650 t26705))
(.right false 206250000000000000000000000
(.stop 47 t28653 t26704)
(.stop 23 t28653 t26705)))
(.left true 2720776367187500000000000000
(.right false 206250000000000000000000000
(.left false 843750000000000000000000000
(.stop 47 t28656 t26704)
(.stop 47 t28657 t26704))
(.stop 31 t28821 t26705))
(.right false 206250000000000000000000000
(.left false 843750000000000000000000000
(.stop 31 t28658 t26704)
(.stop 47 t28659 t26704))
(.stop 31 t28822 t26705)))))
(.left true 2513574218750000000000000000
(.right false 618750000000000000000000000
(.left false 812500000000000000000000000
(.stop 31 t28819 t27315)
(.stop 47 t28823 t27315))
(.left false 812500000000000000000000000
(.stop 31 t28819 t26711)
(.stop 31 t28823 t26711)))
(.right false 618750000000000000000000000
(.left false 812500000000000000000000000
(.stop 31 t28824 t27315)
(.stop 31 t28825 t27315))
(.left false 812500000000000000000000000
(.stop 23 t28824 t26711)
(.stop 31 t28825 t26711)))))
(.right false 412500000000000000000000000
(.left true 2513574218750000000000000000
(.left false 937500000000000000000000000
(.right false 206250000000000000000000000
(.left true 2315581054687500000000000000
(.left false 906250000000000000000000000
(.stop 47 t28666 t26704)
(.stop 47 t28667 t26704))
(.left false 906250000000000000000000000
(.stop 47 t28668 t26704)
(.stop 63 t28669 t26704)))
(.left true 2315581054687500000000000000
(.stop 47 t28826 t26705)
(.stop 31 t28827 t26705)))
(.right false 206250000000000000000000000
(.left true 2315581054687500000000000000
(.left false 968750000000000000000000000
(.stop 47 t28674 t26704)
(.stop 47 t28675 t26704))
(.left false 968750000000000000000000000
(.left true 2413426513671875000000000000
(.stop 47 t28676 t26704)
(.stop 47 t28677 t26704))
(.left true 2413426513671875000000000000
(.stop 47 t28678 t26704)
(.stop 47 t28679 t26704))))
(.left true 2315581054687500000000000000
(.stop 47 t28828 t26705)
(.stop 47 t28829 t26705))))
(.left false 937500000000000000000000000
(.left true 2720776367187500000000000000
(.right false 206250000000000000000000000
(.left false 906250000000000000000000000
(.stop 47 t28680 t26704)
(.left true 2616024169921875000000000000
(.stop 47 t28684 t26704)
(.stop 47 t28685 t26704)))
(.stop 31 t28830 t26705))
(.right false 206250000000000000000000000
(.left false 906250000000000000000000000
(.stop 47 t28686 t26704)
(.left true 2827830810546875000000000000
(.stop 31 t28690 t26704)
(.stop 31 t28691 t26704)))
(.stop 31 t28831 t26705)))
(.left true 2720776367187500000000000000
(.right false 206250000000000000000000000
(.left false 968750000000000000000000000
(.left true 2616024169921875000000000000
(.stop 47 t28692 t26704)
(.stop 47 t28693 t26704))
(.left true 2616024169921875000000000000
(.stop 47 t28694 t26704)
(.stop 47 t28695 t26704)))
(.stop 47 t28832 t26705))
(.right false 206250000000000000000000000
(.left false 968750000000000000000000000
(.left true 2827830810546875000000000000
(.stop 47 t28696 t26704)
(.stop 31 t28697 t26704))
(.left true 2827830810546875000000000000
(.stop 47 t28698 t26704)
(.stop 47 t28699 t26704)))
(.stop 31 t28833 t26705)))))
(.left true 2513574218750000000000000000
(.right false 618750000000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t28834 t27315)
(.stop 47 t28835 t27315))
(.left false 937500000000000000000000000
(.stop 47 t28834 t26711)
(.stop 47 t28835 t26711)))
(.left false 937500000000000000000000000
(.right false 618750000000000000000000000
(.stop 31 t28836 t27315)
(.stop 31 t28836 t26711))
(.right false 618750000000000000000000000
(.stop 47 t28837 t27315)
(.stop 31 t28837 t26711)))))))
(.left true 3894921875000000000000000000
(.left false 875000000000000000000000000
(.right false 412500000000000000000000000
(.left true 3397636718750000000000000000
(.left false 812500000000000000000000000
(.left true 3162807617187500000000000000
(.right false 206250000000000000000000000
(.stop 31 t28701 t26704)
(.stop 23 t28701 t26705))
(.right false 206250000000000000000000000
(.stop 31 t28702 t26704)
(.stop 23 t28702 t26705)))
(.left true 3162807617187500000000000000
(.right false 206250000000000000000000000
(.left false 843750000000000000000000000
(.stop 31 t28703 t26704)
(.stop 31 t28704 t26704))
(.stop 23 t28838 t26705))
(.right false 206250000000000000000000000
(.stop 31 t28705 t26704)
(.stop 23 t28705 t26705))))
(.left false 812500000000000000000000000
(.left true 3641674804687500000000000000
(.stop 31 t28706 t27312)
(.stop 23 t28707 t27312))
(.left true 3641674804687500000000000000
(.right false 206250000000000000000000000
(.stop 23 t28708 t26704)
(.stop 23 t28708 t26705))
(.stop 23 t28709 t27312))))
(.left true 3397636718750000000000000000
(.left false 812500000000000000000000000
(.right false 618750000000000000000000000
(.stop 23 t28839 t27315)
(.stop 23 t28839 t26711))
(.right false 618750000000000000000000000
(.stop 23 t28840 t27315)
(.stop 23 t28840 t26711)))
(.left false 812500000000000000000000000
(.stop 23 t28841 t27322)
(.stop 23 t28842 t27322))))
(.right false 412500000000000000000000000
(.left true 3397636718750000000000000000
(.left false 937500000000000000000000000
(.left true 3162807617187500000000000000
(.right false 206250000000000000000000000
(.left false 906250000000000000000000000
(.stop 31 t28714 t26704)
(.stop 47 t28715 t26704))
(.stop 31 t28843 t26705))
(.right false 206250000000000000000000000
(.left false 906250000000000000000000000
(.stop 31 t28716 t26704)
(.stop 31 t28717 t26704))
(.stop 23 t28844 t26705)))
(.left true 3162807617187500000000000000
(.right false 206250000000000000000000000
(.left false 968750000000000000000000000
(.stop 47 t28718 t26704)
(.left true 3048846435546875000000000000
(.stop 31 t28719 t26704)
(.stop 31 t28720 t26704)))
(.stop 31 t28845 t26705))
(.right false 206250000000000000000000000
(.left false 968750000000000000000000000
(.stop 31 t28723 t26704)
(.stop 31 t28724 t26704))
(.stop 23 t28846 t26705))))
(.left false 937500000000000000000000000
(.left true 3641674804687500000000000000
(.right false 206250000000000000000000000
(.stop 31 t28738 t26704)
(.stop 23 t28738 t26705))
(.stop 31 t28727 t27312))
(.left true 3641674804687500000000000000
(.left false 968750000000000000000000000
(.stop 31 t28728 t27312)
(.right false 206250000000000000000000000
(.stop 31 t28729 t26704)
(.stop 23 t28729 t26705)))
(.left false 968750000000000000000000000
(.stop 23 t28730 t27312)
(.stop 23 t28731 t27312)))))
(.left true 3397636718750000000000000000
(.left false 937500000000000000000000000
(.right false 618750000000000000000000000
(.stop 31 t28847 t27315)
(.stop 23 t28847 t26711))
(.right false 618750000000000000000000000
(.stop 31 t28848 t27315)
(.stop 23 t28848 t26711)))
(.left false 937500000000000000000000000
(.right false 618750000000000000000000000
(.stop 23 t28849 t27315)
(.stop 23 t28849 t26711))
(.right false 618750000000000000000000000
(.stop 23 t28850 t27315)
(.stop 23 t28850 t26711))))))
(.left false 875000000000000000000000000
(.left true 4429042968750000000000000000
(.right false 412500000000000000000000000
(.left false 812500000000000000000000000
(.left true 4157377929687500000000000000
(.stop 23 t28743 t27312)
(.stop 23 t28744 t27312))
(.left true 4157377929687500000000000000
(.stop 23 t28741 t27312)
(.stop 23 t28742 t27312)))
(.left false 812500000000000000000000000
(.stop 23 t28740 t27322)
(.stop 23 t28851 t27322)))
(.right false 412500000000000000000000000
(.left false 812500000000000000000000000
(.stop 23 t28745 t27312)
(.stop 23 t28746 t27312))
(.left false 812500000000000000000000000
(.stop 15 t28745 t27322)
(.stop 15 t28746 t27322))))
(.left true 4429042968750000000000000000
(.right false 412500000000000000000000000
(.left false 937500000000000000000000000
(.left true 4157377929687500000000000000
(.stop 23 t28751 t27312)
(.stop 23 t28752 t27312))
(.left true 4157377929687500000000000000
(.stop 31 t28753 t27312)
(.stop 23 t28754 t27312)))
(.left false 937500000000000000000000000
(.stop 23 t28852 t27322)
(.stop 23 t28853 t27322)))
(.right false 412500000000000000000000000
(.left false 937500000000000000000000000
(.left true 4709916992187500000000000000
(.stop 23 t28755 t27312)
(.stop 15 t28756 t27312))
(.left true 4709916992187500000000000000
(.stop 23 t28757 t27312)
(.stop 15 t28758 t27312)))
(.left false 937500000000000000000000000
(.stop 15 t28854 t27322)
(.stop 23 t28855 t27322))))))))))

theorem tree00_ok : Route.test 92 359 51993542796367 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R055
