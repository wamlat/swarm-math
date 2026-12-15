import Subthree.CheckedTree
import Subthree.Sides.Part326
import Subthree.Sides.Part327
import Subthree.Sides.Part328
import Subthree.Sides.Part329
import Subthree.Sides.Part330
import Subthree.Sides.Part331
import Subthree.Sides.Part372
import Subthree.Sides.Part373
import Subthree.Sides.Part375
import Subthree.Sides.Part376
import Subthree.Sides.Part377

/-! All 1588 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R060
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b4,12,9,-3,86591293,60933210706583⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨240,92,0,30⟩
def gy : Grid := ⟨180,92,0,0⟩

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

def t26154 : Card gx false := ⟨Group326.side26154,Group326.side26154_sound⟩
def t30690 : Card gy true := ⟨Group372.side30690,Group372.side30690_sound⟩
def t30691 : Card gy true := ⟨Group372.side30691,Group372.side30691_sound⟩
def t26157 : Card gx false := ⟨Group326.side26157,Group326.side26157_sound⟩
def t30693 : Card gy true := ⟨Group372.side30693,Group372.side30693_sound⟩
def t26159 : Card gx false := ⟨Group326.side26159,Group326.side26159_sound⟩
def t26160 : Card gx false := ⟨Group326.side26160,Group326.side26160_sound⟩
def t26161 : Card gx false := ⟨Group326.side26161,Group326.side26161_sound⟩
def t30699 : Card gy true := ⟨Group372.side30699,Group372.side30699_sound⟩
def t30700 : Card gy true := ⟨Group372.side30700,Group372.side30700_sound⟩
def t30703 : Card gy true := ⟨Group372.side30703,Group372.side30703_sound⟩
def t30704 : Card gy true := ⟨Group372.side30704,Group372.side30704_sound⟩
def t30705 : Card gy true := ⟨Group372.side30705,Group372.side30705_sound⟩
def t30706 : Card gy true := ⟨Group372.side30706,Group372.side30706_sound⟩
def t30707 : Card gy true := ⟨Group372.side30707,Group372.side30707_sound⟩
def t26171 : Card gx false := ⟨Group326.side26171,Group326.side26171_sound⟩
def t26172 : Card gx false := ⟨Group326.side26172,Group326.side26172_sound⟩
def t30710 : Card gy true := ⟨Group372.side30710,Group372.side30710_sound⟩
def t30711 : Card gy true := ⟨Group372.side30711,Group372.side30711_sound⟩
def t26164 : Card gx false := ⟨Group326.side26164,Group326.side26164_sound⟩
def t26165 : Card gx false := ⟨Group326.side26165,Group326.side26165_sound⟩
def t30712 : Card gy true := ⟨Group372.side30712,Group372.side30712_sound⟩
def t30713 : Card gy true := ⟨Group372.side30713,Group372.side30713_sound⟩
def t30714 : Card gy true := ⟨Group372.side30714,Group372.side30714_sound⟩
def t30717 : Card gy true := ⟨Group372.side30717,Group372.side30717_sound⟩
def t30718 : Card gy true := ⟨Group372.side30718,Group372.side30718_sound⟩
def t30716 : Card gy true := ⟨Group372.side30716,Group372.side30716_sound⟩
def t26179 : Card gx false := ⟨Group326.side26179,Group326.side26179_sound⟩
def t26180 : Card gx false := ⟨Group326.side26180,Group326.side26180_sound⟩
def t26181 : Card gx false := ⟨Group326.side26181,Group326.side26181_sound⟩
def t26182 : Card gx false := ⟨Group326.side26182,Group326.side26182_sound⟩
def t30719 : Card gy true := ⟨Group372.side30719,Group372.side30719_sound⟩
def t30720 : Card gy true := ⟨Group372.side30720,Group372.side30720_sound⟩
def t26187 : Card gx false := ⟨Group326.side26187,Group326.side26187_sound⟩
def t26188 : Card gx false := ⟨Group326.side26188,Group326.side26188_sound⟩
def t26189 : Card gx false := ⟨Group326.side26189,Group326.side26189_sound⟩
def t26190 : Card gx false := ⟨Group326.side26190,Group326.side26190_sound⟩
def t26191 : Card gx false := ⟨Group326.side26191,Group326.side26191_sound⟩
def t30697 : Card gy true := ⟨Group372.side30697,Group372.side30697_sound⟩
def t30698 : Card gy true := ⟨Group372.side30698,Group372.side30698_sound⟩
def t26194 : Card gx false := ⟨Group326.side26194,Group326.side26194_sound⟩
def t26197 : Card gx false := ⟨Group326.side26197,Group326.side26197_sound⟩
def t26198 : Card gx false := ⟨Group326.side26198,Group326.side26198_sound⟩
def t26195 : Card gx false := ⟨Group326.side26195,Group326.side26195_sound⟩
def t26196 : Card gx false := ⟨Group326.side26196,Group326.side26196_sound⟩
def t26201 : Card gx false := ⟨Group326.side26201,Group326.side26201_sound⟩
def t26204 : Card gx false := ⟨Group326.side26204,Group326.side26204_sound⟩
def t26205 : Card gx false := ⟨Group326.side26205,Group326.side26205_sound⟩
def t26206 : Card gx false := ⟨Group326.side26206,Group326.side26206_sound⟩
def t26202 : Card gx false := ⟨Group326.side26202,Group326.side26202_sound⟩
def t30729 : Card gy true := ⟨Group372.side30729,Group372.side30729_sound⟩
def t30730 : Card gy true := ⟨Group372.side30730,Group372.side30730_sound⟩
def t26203 : Card gx false := ⟨Group326.side26203,Group326.side26203_sound⟩
def t30743 : Card gy true := ⟨Group372.side30743,Group372.side30743_sound⟩
def t30744 : Card gy true := ⟨Group372.side30744,Group372.side30744_sound⟩
def t30747 : Card gy true := ⟨Group373.side30747,Group373.side30747_sound⟩
def t30748 : Card gy true := ⟨Group373.side30748,Group373.side30748_sound⟩
def t30749 : Card gy true := ⟨Group373.side30749,Group373.side30749_sound⟩
def t30750 : Card gy true := ⟨Group373.side30750,Group373.side30750_sound⟩
def t30751 : Card gy true := ⟨Group373.side30751,Group373.side30751_sound⟩
def t26219 : Card gx false := ⟨Group327.side26219,Group327.side26219_sound⟩
def t26209 : Card gx false := ⟨Group326.side26209,Group326.side26209_sound⟩
def t30715 : Card gy true := ⟨Group372.side30715,Group372.side30715_sound⟩
def t31141 : Card gx false := ⟨Group377.side31141,Group377.side31141_sound⟩
def t26220 : Card gx false := ⟨Group327.side26220,Group327.side26220_sound⟩
def t26210 : Card gx false := ⟨Group326.side26210,Group326.side26210_sound⟩
def t30745 : Card gy true := ⟨Group372.side30745,Group372.side30745_sound⟩
def t30746 : Card gy true := ⟨Group372.side30746,Group372.side30746_sound⟩
def t26225 : Card gx false := ⟨Group327.side26225,Group327.side26225_sound⟩
def t26226 : Card gx false := ⟨Group327.side26226,Group327.side26226_sound⟩
def t26227 : Card gx false := ⟨Group327.side26227,Group327.side26227_sound⟩
def t26228 : Card gx false := ⟨Group327.side26228,Group327.side26228_sound⟩
def t26229 : Card gx false := ⟨Group327.side26229,Group327.side26229_sound⟩
def t31142 : Card gy true := ⟨Group377.side31142,Group377.side31142_sound⟩
def t26223 : Card gx false := ⟨Group327.side26223,Group327.side26223_sound⟩
def t26224 : Card gx false := ⟨Group327.side26224,Group327.side26224_sound⟩
def t30759 : Card gy true := ⟨Group373.side30759,Group373.side30759_sound⟩
def t26231 : Card gx false := ⟨Group327.side26231,Group327.side26231_sound⟩
def t26232 : Card gx false := ⟨Group327.side26232,Group327.side26232_sound⟩
def t31143 : Card gx false := ⟨Group377.side31143,Group377.side31143_sound⟩
def t30762 : Card gy true := ⟨Group373.side30762,Group373.side30762_sound⟩
def t30763 : Card gy true := ⟨Group373.side30763,Group373.side30763_sound⟩
def t30764 : Card gy true := ⟨Group373.side30764,Group373.side30764_sound⟩
def t30765 : Card gy true := ⟨Group373.side30765,Group373.side30765_sound⟩
def t30766 : Card gy true := ⟨Group373.side30766,Group373.side30766_sound⟩
def t30771 : Card gy true := ⟨Group373.side30771,Group373.side30771_sound⟩
def t30772 : Card gy true := ⟨Group373.side30772,Group373.side30772_sound⟩
def t30775 : Card gy true := ⟨Group373.side30775,Group373.side30775_sound⟩
def t26241 : Card gx false := ⟨Group327.side26241,Group327.side26241_sound⟩
def t30778 : Card gy true := ⟨Group373.side30778,Group373.side30778_sound⟩
def t26243 : Card gx false := ⟨Group327.side26243,Group327.side26243_sound⟩
def t30785 : Card gy true := ⟨Group373.side30785,Group373.side30785_sound⟩
def t30786 : Card gy true := ⟨Group373.side30786,Group373.side30786_sound⟩
def t26246 : Card gx false := ⟨Group327.side26246,Group327.side26246_sound⟩
def t26247 : Card gx false := ⟨Group327.side26247,Group327.side26247_sound⟩
def t26183 : Card gx false := ⟨Group326.side26183,Group326.side26183_sound⟩
def t26184 : Card gx false := ⟨Group326.side26184,Group326.side26184_sound⟩
def t26248 : Card gx false := ⟨Group327.side26248,Group327.side26248_sound⟩
def t26249 : Card gx false := ⟨Group327.side26249,Group327.side26249_sound⟩
def t26250 : Card gx false := ⟨Group327.side26250,Group327.side26250_sound⟩
def t26251 : Card gx false := ⟨Group327.side26251,Group327.side26251_sound⟩
def t26252 : Card gx false := ⟨Group327.side26252,Group327.side26252_sound⟩
def t26253 : Card gx false := ⟨Group327.side26253,Group327.side26253_sound⟩
def t30795 : Card gy true := ⟨Group373.side30795,Group373.side30795_sound⟩
def t30796 : Card gy true := ⟨Group373.side30796,Group373.side30796_sound⟩
def t26256 : Card gx false := ⟨Group327.side26256,Group327.side26256_sound⟩
def t26257 : Card gx false := ⟨Group327.side26257,Group327.side26257_sound⟩
def t26258 : Card gx false := ⟨Group327.side26258,Group327.side26258_sound⟩
def t31077 : Card gy true := ⟨Group376.side31077,Group376.side31077_sound⟩
def t26260 : Card gx false := ⟨Group327.side26260,Group327.side26260_sound⟩
def t31144 : Card gy true := ⟨Group377.side31144,Group377.side31144_sound⟩
def t31145 : Card gy true := ⟨Group377.side31145,Group377.side31145_sound⟩
def t31146 : Card gy true := ⟨Group377.side31146,Group377.side31146_sound⟩
def t31147 : Card gy true := ⟨Group377.side31147,Group377.side31147_sound⟩
def t31148 : Card gx false := ⟨Group377.side31148,Group377.side31148_sound⟩
def t31149 : Card gy true := ⟨Group377.side31149,Group377.side31149_sound⟩
def t31150 : Card gx false := ⟨Group377.side31150,Group377.side31150_sound⟩
def t26266 : Card gx false := ⟨Group327.side26266,Group327.side26266_sound⟩
def t26267 : Card gx false := ⟨Group327.side26267,Group327.side26267_sound⟩
def t31151 : Card gy true := ⟨Group377.side31151,Group377.side31151_sound⟩
def t31152 : Card gy true := ⟨Group377.side31152,Group377.side31152_sound⟩
def t26268 : Card gx false := ⟨Group327.side26268,Group327.side26268_sound⟩
def t26269 : Card gx false := ⟨Group327.side26269,Group327.side26269_sound⟩
def t26270 : Card gx false := ⟨Group327.side26270,Group327.side26270_sound⟩
def t26271 : Card gx false := ⟨Group327.side26271,Group327.side26271_sound⟩
def t26272 : Card gx false := ⟨Group327.side26272,Group327.side26272_sound⟩
def t26273 : Card gx false := ⟨Group327.side26273,Group327.side26273_sound⟩
def t31153 : Card gy true := ⟨Group377.side31153,Group377.side31153_sound⟩
def t31154 : Card gy true := ⟨Group377.side31154,Group377.side31154_sound⟩
def t31155 : Card gx false := ⟨Group377.side31155,Group377.side31155_sound⟩
def t31156 : Card gy true := ⟨Group377.side31156,Group377.side31156_sound⟩
def t31157 : Card gx false := ⟨Group377.side31157,Group377.side31157_sound⟩
def t26277 : Card gx false := ⟨Group327.side26277,Group327.side26277_sound⟩
def t26278 : Card gx false := ⟨Group327.side26278,Group327.side26278_sound⟩
def t31078 : Card gy true := ⟨Group376.side31078,Group376.side31078_sound⟩
def t26279 : Card gx false := ⟨Group327.side26279,Group327.side26279_sound⟩
def t26280 : Card gx false := ⟨Group327.side26280,Group327.side26280_sound⟩
def t26281 : Card gx false := ⟨Group327.side26281,Group327.side26281_sound⟩
def t26282 : Card gx false := ⟨Group327.side26282,Group327.side26282_sound⟩
def t26283 : Card gx false := ⟨Group327.side26283,Group327.side26283_sound⟩
def t26284 : Card gx false := ⟨Group327.side26284,Group327.side26284_sound⟩
def t30789 : Card gy true := ⟨Group373.side30789,Group373.side30789_sound⟩
def t26286 : Card gx false := ⟨Group327.side26286,Group327.side26286_sound⟩
def t26289 : Card gx false := ⟨Group327.side26289,Group327.side26289_sound⟩
def t31158 : Card gy true := ⟨Group377.side31158,Group377.side31158_sound⟩
def t31159 : Card gy true := ⟨Group377.side31159,Group377.side31159_sound⟩
def t26290 : Card gx false := ⟨Group327.side26290,Group327.side26290_sound⟩
def t31160 : Card gx false := ⟨Group377.side31160,Group377.side31160_sound⟩
def t31161 : Card gx false := ⟨Group377.side31161,Group377.side31161_sound⟩
def t26297 : Card gx false := ⟨Group328.side26297,Group328.side26297_sound⟩
def t26300 : Card gx false := ⟨Group328.side26300,Group328.side26300_sound⟩
def t26301 : Card gx false := ⟨Group328.side26301,Group328.side26301_sound⟩
def t26299 : Card gx false := ⟨Group328.side26299,Group328.side26299_sound⟩
def t26302 : Card gx false := ⟨Group328.side26302,Group328.side26302_sound⟩
def t26304 : Card gx false := ⟨Group328.side26304,Group328.side26304_sound⟩
def t26305 : Card gx false := ⟨Group328.side26305,Group328.side26305_sound⟩
def t26306 : Card gx false := ⟨Group328.side26306,Group328.side26306_sound⟩
def t26309 : Card gx false := ⟨Group328.side26309,Group328.side26309_sound⟩
def t26310 : Card gx false := ⟨Group328.side26310,Group328.side26310_sound⟩
def t26311 : Card gx false := ⟨Group328.side26311,Group328.side26311_sound⟩
def t26312 : Card gx false := ⟨Group328.side26312,Group328.side26312_sound⟩
def t26313 : Card gx false := ⟨Group328.side26313,Group328.side26313_sound⟩
def t26314 : Card gx false := ⟨Group328.side26314,Group328.side26314_sound⟩
def t26315 : Card gx false := ⟨Group328.side26315,Group328.side26315_sound⟩
def t30791 : Card gy true := ⟨Group373.side30791,Group373.side30791_sound⟩
def t26316 : Card gx false := ⟨Group328.side26316,Group328.side26316_sound⟩
def t26317 : Card gx false := ⟨Group328.side26317,Group328.side26317_sound⟩
def t26318 : Card gx false := ⟨Group328.side26318,Group328.side26318_sound⟩
def t26319 : Card gx false := ⟨Group328.side26319,Group328.side26319_sound⟩
def t26320 : Card gx false := ⟨Group328.side26320,Group328.side26320_sound⟩
def t26321 : Card gx false := ⟨Group328.side26321,Group328.side26321_sound⟩
def t26322 : Card gx false := ⟨Group328.side26322,Group328.side26322_sound⟩
def t26323 : Card gx false := ⟨Group328.side26323,Group328.side26323_sound⟩
def t26324 : Card gx false := ⟨Group328.side26324,Group328.side26324_sound⟩
def t26325 : Card gx false := ⟨Group328.side26325,Group328.side26325_sound⟩
def t26326 : Card gx false := ⟨Group328.side26326,Group328.side26326_sound⟩
def t26328 : Card gx false := ⟨Group328.side26328,Group328.side26328_sound⟩
def t26329 : Card gx false := ⟨Group328.side26329,Group328.side26329_sound⟩
def t26330 : Card gx false := ⟨Group328.side26330,Group328.side26330_sound⟩
def t26331 : Card gx false := ⟨Group328.side26331,Group328.side26331_sound⟩
def t26332 : Card gx false := ⟨Group328.side26332,Group328.side26332_sound⟩
def t26333 : Card gx false := ⟨Group328.side26333,Group328.side26333_sound⟩
def t30769 : Card gy true := ⟨Group373.side30769,Group373.side30769_sound⟩
def t30770 : Card gy true := ⟨Group373.side30770,Group373.side30770_sound⟩
def t30783 : Card gy true := ⟨Group373.side30783,Group373.side30783_sound⟩
def t26213 : Card gx false := ⟨Group326.side26213,Group326.side26213_sound⟩
def t30784 : Card gy true := ⟨Group373.side30784,Group373.side30784_sound⟩
def t26215 : Card gx false := ⟨Group326.side26215,Group326.side26215_sound⟩
def t26217 : Card gx false := ⟨Group326.side26217,Group326.side26217_sound⟩
def t26218 : Card gx false := ⟨Group327.side26218,Group327.side26218_sound⟩
def t26338 : Card gx false := ⟨Group328.side26338,Group328.side26338_sound⟩
def t26339 : Card gx false := ⟨Group328.side26339,Group328.side26339_sound⟩
def t26340 : Card gx false := ⟨Group328.side26340,Group328.side26340_sound⟩
def t26341 : Card gx false := ⟨Group328.side26341,Group328.side26341_sound⟩
def t26342 : Card gx false := ⟨Group328.side26342,Group328.side26342_sound⟩
def t26343 : Card gx false := ⟨Group328.side26343,Group328.side26343_sound⟩
def t26344 : Card gx false := ⟨Group328.side26344,Group328.side26344_sound⟩
def t26345 : Card gx false := ⟨Group328.side26345,Group328.side26345_sound⟩
def t26346 : Card gx false := ⟨Group328.side26346,Group328.side26346_sound⟩
def t26347 : Card gx false := ⟨Group328.side26347,Group328.side26347_sound⟩
def t26348 : Card gx false := ⟨Group328.side26348,Group328.side26348_sound⟩
def t26349 : Card gx false := ⟨Group328.side26349,Group328.side26349_sound⟩
def t26350 : Card gx false := ⟨Group328.side26350,Group328.side26350_sound⟩
def t26351 : Card gx false := ⟨Group328.side26351,Group328.side26351_sound⟩
def t26352 : Card gx false := ⟨Group328.side26352,Group328.side26352_sound⟩
def t26353 : Card gx false := ⟨Group328.side26353,Group328.side26353_sound⟩
def t26354 : Card gx false := ⟨Group328.side26354,Group328.side26354_sound⟩
def t26355 : Card gx false := ⟨Group328.side26355,Group328.side26355_sound⟩
def t26356 : Card gx false := ⟨Group328.side26356,Group328.side26356_sound⟩
def t31162 : Card gx false := ⟨Group377.side31162,Group377.side31162_sound⟩
def t31163 : Card gx false := ⟨Group377.side31163,Group377.side31163_sound⟩
def t26358 : Card gx false := ⟨Group328.side26358,Group328.side26358_sound⟩
def t26359 : Card gx false := ⟨Group328.side26359,Group328.side26359_sound⟩
def t26360 : Card gx false := ⟨Group328.side26360,Group328.side26360_sound⟩
def t26361 : Card gx false := ⟨Group328.side26361,Group328.side26361_sound⟩
def t31164 : Card gx false := ⟨Group377.side31164,Group377.side31164_sound⟩
def t31165 : Card gx false := ⟨Group377.side31165,Group377.side31165_sound⟩
def t26362 : Card gx false := ⟨Group328.side26362,Group328.side26362_sound⟩
def t26363 : Card gx false := ⟨Group328.side26363,Group328.side26363_sound⟩
def t26364 : Card gx false := ⟨Group328.side26364,Group328.side26364_sound⟩
def t26365 : Card gx false := ⟨Group328.side26365,Group328.side26365_sound⟩
def t26366 : Card gx false := ⟨Group328.side26366,Group328.side26366_sound⟩
def t26367 : Card gx false := ⟨Group328.side26367,Group328.side26367_sound⟩
def t26368 : Card gx false := ⟨Group328.side26368,Group328.side26368_sound⟩
def t26369 : Card gx false := ⟨Group328.side26369,Group328.side26369_sound⟩
def t26370 : Card gx false := ⟨Group328.side26370,Group328.side26370_sound⟩
def t26371 : Card gx false := ⟨Group328.side26371,Group328.side26371_sound⟩
def t26372 : Card gx false := ⟨Group328.side26372,Group328.side26372_sound⟩
def t26373 : Card gx false := ⟨Group328.side26373,Group328.side26373_sound⟩
def t26374 : Card gx false := ⟨Group328.side26374,Group328.side26374_sound⟩
def t26375 : Card gx false := ⟨Group328.side26375,Group328.side26375_sound⟩
def t31166 : Card gx false := ⟨Group377.side31166,Group377.side31166_sound⟩
def t26378 : Card gx false := ⟨Group328.side26378,Group328.side26378_sound⟩
def t30928 : Card gy true := ⟨Group375.side30928,Group375.side30928_sound⟩
def t26380 : Card gx false := ⟨Group328.side26380,Group328.side26380_sound⟩
def t26381 : Card gx false := ⟨Group328.side26381,Group328.side26381_sound⟩
def t30931 : Card gy true := ⟨Group375.side30931,Group375.side30931_sound⟩
def t26383 : Card gx false := ⟨Group328.side26383,Group328.side26383_sound⟩
def t26384 : Card gx false := ⟨Group328.side26384,Group328.side26384_sound⟩
def t26385 : Card gx false := ⟨Group328.side26385,Group328.side26385_sound⟩
def t26390 : Card gx false := ⟨Group328.side26390,Group328.side26390_sound⟩
def t26391 : Card gx false := ⟨Group328.side26391,Group328.side26391_sound⟩
def t26386 : Card gx false := ⟨Group328.side26386,Group328.side26386_sound⟩
def t26387 : Card gx false := ⟨Group328.side26387,Group328.side26387_sound⟩
def t26392 : Card gx false := ⟨Group328.side26392,Group328.side26392_sound⟩
def t26393 : Card gx false := ⟨Group328.side26393,Group328.side26393_sound⟩
def t26396 : Card gx false := ⟨Group328.side26396,Group328.side26396_sound⟩
def t26397 : Card gx false := ⟨Group328.side26397,Group328.side26397_sound⟩
def t26398 : Card gx false := ⟨Group328.side26398,Group328.side26398_sound⟩
def t31167 : Card gx false := ⟨Group377.side31167,Group377.side31167_sound⟩
def t26399 : Card gx false := ⟨Group328.side26399,Group328.side26399_sound⟩
def t26400 : Card gx false := ⟨Group328.side26400,Group328.side26400_sound⟩
def t26401 : Card gx false := ⟨Group328.side26401,Group328.side26401_sound⟩
def t26461 : Card gx false := ⟨Group329.side26461,Group329.side26461_sound⟩
def t26404 : Card gx false := ⟨Group329.side26404,Group329.side26404_sound⟩
def t26405 : Card gx false := ⟨Group329.side26405,Group329.side26405_sound⟩
def t26376 : Card gx false := ⟨Group328.side26376,Group328.side26376_sound⟩
def t26377 : Card gx false := ⟨Group328.side26377,Group328.side26377_sound⟩
def t26407 : Card gx false := ⟨Group329.side26407,Group329.side26407_sound⟩
def t26408 : Card gx false := ⟨Group329.side26408,Group329.side26408_sound⟩
def t26415 : Card gx false := ⟨Group329.side26415,Group329.side26415_sound⟩
def t26416 : Card gx false := ⟨Group329.side26416,Group329.side26416_sound⟩
def t26409 : Card gx false := ⟨Group329.side26409,Group329.side26409_sound⟩
def t26410 : Card gx false := ⟨Group329.side26410,Group329.side26410_sound⟩
def t26417 : Card gx false := ⟨Group329.side26417,Group329.side26417_sound⟩
def t30950 : Card gy true := ⟨Group375.side30950,Group375.side30950_sound⟩
def t26419 : Card gx false := ⟨Group329.side26419,Group329.side26419_sound⟩
def t26420 : Card gx false := ⟨Group329.side26420,Group329.side26420_sound⟩
def t26421 : Card gx false := ⟨Group329.side26421,Group329.side26421_sound⟩
def t31168 : Card gy true := ⟨Group377.side31168,Group377.side31168_sound⟩
def t31169 : Card gy true := ⟨Group377.side31169,Group377.side31169_sound⟩
def t30954 : Card gy true := ⟨Group375.side30954,Group375.side30954_sound⟩
def t26425 : Card gx false := ⟨Group329.side26425,Group329.side26425_sound⟩
def t26426 : Card gx false := ⟨Group329.side26426,Group329.side26426_sound⟩
def t26427 : Card gx false := ⟨Group329.side26427,Group329.side26427_sound⟩
def t26428 : Card gx false := ⟨Group329.side26428,Group329.side26428_sound⟩
def t26429 : Card gx false := ⟨Group329.side26429,Group329.side26429_sound⟩
def t31170 : Card gx false := ⟨Group377.side31170,Group377.side31170_sound⟩
def t26389 : Card gx false := ⟨Group328.side26389,Group328.side26389_sound⟩
def t26430 : Card gx false := ⟨Group329.side26430,Group329.side26430_sound⟩
def t26432 : Card gx false := ⟨Group329.side26432,Group329.side26432_sound⟩
def t26433 : Card gx false := ⟨Group329.side26433,Group329.side26433_sound⟩
def t26434 : Card gx false := ⟨Group329.side26434,Group329.side26434_sound⟩
def t26435 : Card gx false := ⟨Group329.side26435,Group329.side26435_sound⟩
def t26394 : Card gx false := ⟨Group328.side26394,Group328.side26394_sound⟩
def t26395 : Card gx false := ⟨Group328.side26395,Group328.side26395_sound⟩
def t26388 : Card gx false := ⟨Group328.side26388,Group328.side26388_sound⟩
def t26431 : Card gx false := ⟨Group329.side26431,Group329.side26431_sound⟩
def t26454 : Card gx false := ⟨Group329.side26454,Group329.side26454_sound⟩
def t26455 : Card gx false := ⟨Group329.side26455,Group329.side26455_sound⟩
def t26452 : Card gx false := ⟨Group329.side26452,Group329.side26452_sound⟩
def t26453 : Card gx false := ⟨Group329.side26453,Group329.side26453_sound⟩
def t26456 : Card gx false := ⟨Group329.side26456,Group329.side26456_sound⟩
def t26457 : Card gx false := ⟨Group329.side26457,Group329.side26457_sound⟩
def t26402 : Card gx false := ⟨Group328.side26402,Group328.side26402_sound⟩
def t26403 : Card gx false := ⟨Group328.side26403,Group328.side26403_sound⟩
def t26462 : Card gx false := ⟨Group329.side26462,Group329.side26462_sound⟩
def t26463 : Card gx false := ⟨Group329.side26463,Group329.side26463_sound⟩
def t30976 : Card gy true := ⟨Group375.side30976,Group375.side30976_sound⟩
def t26465 : Card gx false := ⟨Group329.side26465,Group329.side26465_sound⟩
def t26466 : Card gx false := ⟨Group329.side26466,Group329.side26466_sound⟩
def t26467 : Card gx false := ⟨Group329.side26467,Group329.side26467_sound⟩
def t26468 : Card gx false := ⟨Group329.side26468,Group329.side26468_sound⟩
def t26469 : Card gx false := ⟨Group329.side26469,Group329.side26469_sound⟩
def t30980 : Card gy true := ⟨Group375.side30980,Group375.side30980_sound⟩
def t26471 : Card gx false := ⟨Group329.side26471,Group329.side26471_sound⟩
def t26472 : Card gx false := ⟨Group329.side26472,Group329.side26472_sound⟩
def t26473 : Card gx false := ⟨Group329.side26473,Group329.side26473_sound⟩
def t26474 : Card gx false := ⟨Group329.side26474,Group329.side26474_sound⟩
def t26475 : Card gx false := ⟨Group329.side26475,Group329.side26475_sound⟩
def t26478 : Card gx false := ⟨Group329.side26478,Group329.side26478_sound⟩
def t26479 : Card gx false := ⟨Group329.side26479,Group329.side26479_sound⟩
def t26476 : Card gx false := ⟨Group329.side26476,Group329.side26476_sound⟩
def t26477 : Card gx false := ⟨Group329.side26477,Group329.side26477_sound⟩
def t26480 : Card gx false := ⟨Group329.side26480,Group329.side26480_sound⟩
def t26481 : Card gx false := ⟨Group329.side26481,Group329.side26481_sound⟩
def t26484 : Card gx false := ⟨Group329.side26484,Group329.side26484_sound⟩
def t26485 : Card gx false := ⟨Group329.side26485,Group329.side26485_sound⟩
def t26488 : Card gx false := ⟨Group329.side26488,Group329.side26488_sound⟩
def t26489 : Card gx false := ⟨Group329.side26489,Group329.side26489_sound⟩
def t26492 : Card gx false := ⟨Group329.side26492,Group329.side26492_sound⟩
def t26493 : Card gx false := ⟨Group329.side26493,Group329.side26493_sound⟩
def t26494 : Card gx false := ⟨Group329.side26494,Group329.side26494_sound⟩
def t26495 : Card gx false := ⟨Group329.side26495,Group329.side26495_sound⟩
def t26498 : Card gx false := ⟨Group329.side26498,Group329.side26498_sound⟩
def t26499 : Card gx false := ⟨Group329.side26499,Group329.side26499_sound⟩
def t26482 : Card gx false := ⟨Group329.side26482,Group329.side26482_sound⟩
def t26483 : Card gx false := ⟨Group329.side26483,Group329.side26483_sound⟩
def t26502 : Card gx false := ⟨Group329.side26502,Group329.side26502_sound⟩
def t26503 : Card gx false := ⟨Group329.side26503,Group329.side26503_sound⟩
def t26490 : Card gx false := ⟨Group329.side26490,Group329.side26490_sound⟩
def t26491 : Card gx false := ⟨Group329.side26491,Group329.side26491_sound⟩
def t26486 : Card gx false := ⟨Group329.side26486,Group329.side26486_sound⟩
def t26487 : Card gx false := ⟨Group329.side26487,Group329.side26487_sound⟩
def t26506 : Card gx false := ⟨Group329.side26506,Group329.side26506_sound⟩
def t26507 : Card gx false := ⟨Group329.side26507,Group329.side26507_sound⟩
def t26508 : Card gx false := ⟨Group329.side26508,Group329.side26508_sound⟩
def t26509 : Card gx false := ⟨Group329.side26509,Group329.side26509_sound⟩
def t26520 : Card gx false := ⟨Group329.side26520,Group329.side26520_sound⟩
def t31171 : Card gx false := ⟨Group377.side31171,Group377.side31171_sound⟩
def t26521 : Card gx false := ⟨Group330.side26521,Group330.side26521_sound⟩
def t26522 : Card gx false := ⟨Group330.side26522,Group330.side26522_sound⟩
def t26525 : Card gx false := ⟨Group330.side26525,Group330.side26525_sound⟩
def t31172 : Card gx false := ⟨Group377.side31172,Group377.side31172_sound⟩
def t26526 : Card gx false := ⟨Group330.side26526,Group330.side26526_sound⟩
def t26527 : Card gx false := ⟨Group330.side26527,Group330.side26527_sound⟩
def t30741 : Card gy true := ⟨Group372.side30741,Group372.side30741_sound⟩
def t30742 : Card gy true := ⟨Group372.side30742,Group372.side30742_sound⟩
def t26538 : Card gx false := ⟨Group330.side26538,Group330.side26538_sound⟩
def t26555 : Card gx false := ⟨Group330.side26555,Group330.side26555_sound⟩
def t26539 : Card gx false := ⟨Group330.side26539,Group330.side26539_sound⟩
def t26540 : Card gx false := ⟨Group330.side26540,Group330.side26540_sound⟩
def t26667 : Card gx false := ⟨Group331.side26667,Group331.side26667_sound⟩
def t26545 : Card gx false := ⟨Group330.side26545,Group330.side26545_sound⟩
def t26546 : Card gx false := ⟨Group330.side26546,Group330.side26546_sound⟩
def t26543 : Card gx false := ⟨Group330.side26543,Group330.side26543_sound⟩
def t26544 : Card gx false := ⟨Group330.side26544,Group330.side26544_sound⟩
def t26547 : Card gx false := ⟨Group330.side26547,Group330.side26547_sound⟩
def t26548 : Card gx false := ⟨Group330.side26548,Group330.side26548_sound⟩
def t26664 : Card gx false := ⟨Group331.side26664,Group331.side26664_sound⟩
def t26553 : Card gx false := ⟨Group330.side26553,Group330.side26553_sound⟩
def t26551 : Card gx false := ⟨Group330.side26551,Group330.side26551_sound⟩
def t26552 : Card gx false := ⟨Group330.side26552,Group330.side26552_sound⟩
def t26541 : Card gx false := ⟨Group330.side26541,Group330.side26541_sound⟩
def t26542 : Card gx false := ⟨Group330.side26542,Group330.side26542_sound⟩
def t31173 : Card gx false := ⟨Group377.side31173,Group377.side31173_sound⟩
def t31006 : Card gy true := ⟨Group375.side31006,Group375.side31006_sound⟩
def t26559 : Card gx false := ⟨Group330.side26559,Group330.side26559_sound⟩
def t26560 : Card gx false := ⟨Group330.side26560,Group330.side26560_sound⟩
def t26561 : Card gx false := ⟨Group330.side26561,Group330.side26561_sound⟩
def t26562 : Card gx false := ⟨Group330.side26562,Group330.side26562_sound⟩
def t26563 : Card gx false := ⟨Group330.side26563,Group330.side26563_sound⟩
def t26564 : Card gx false := ⟨Group330.side26564,Group330.side26564_sound⟩
def t26565 : Card gx false := ⟨Group330.side26565,Group330.side26565_sound⟩
def t26566 : Card gx false := ⟨Group330.side26566,Group330.side26566_sound⟩
def t26569 : Card gx false := ⟨Group330.side26569,Group330.side26569_sound⟩
def t26570 : Card gx false := ⟨Group330.side26570,Group330.side26570_sound⟩
def t26571 : Card gx false := ⟨Group330.side26571,Group330.side26571_sound⟩
def t26572 : Card gx false := ⟨Group330.side26572,Group330.side26572_sound⟩
def t26573 : Card gx false := ⟨Group330.side26573,Group330.side26573_sound⟩
def t26574 : Card gx false := ⟨Group330.side26574,Group330.side26574_sound⟩
def t26575 : Card gx false := ⟨Group330.side26575,Group330.side26575_sound⟩
def t26576 : Card gx false := ⟨Group330.side26576,Group330.side26576_sound⟩
def t26669 : Card gx false := ⟨Group331.side26669,Group331.side26669_sound⟩
def t26579 : Card gx false := ⟨Group330.side26579,Group330.side26579_sound⟩
def t26580 : Card gx false := ⟨Group330.side26580,Group330.side26580_sound⟩
def t26581 : Card gx false := ⟨Group330.side26581,Group330.side26581_sound⟩
def t31069 : Card gy true := ⟨Group376.side31069,Group376.side31069_sound⟩
def t31070 : Card gy true := ⟨Group376.side31070,Group376.side31070_sound⟩
def t26411 : Card gx false := ⟨Group329.side26411,Group329.side26411_sound⟩
def t26412 : Card gx false := ⟨Group329.side26412,Group329.side26412_sound⟩
def t26584 : Card gx false := ⟨Group330.side26584,Group330.side26584_sound⟩
def t26585 : Card gx false := ⟨Group330.side26585,Group330.side26585_sound⟩
def t26588 : Card gx false := ⟨Group330.side26588,Group330.side26588_sound⟩
def t26589 : Card gx false := ⟨Group330.side26589,Group330.side26589_sound⟩
def t26587 : Card gx false := ⟨Group330.side26587,Group330.side26587_sound⟩
def t26590 : Card gx false := ⟨Group330.side26590,Group330.side26590_sound⟩
def t26591 : Card gx false := ⟨Group330.side26591,Group330.side26591_sound⟩
def t26592 : Card gx false := ⟨Group330.side26592,Group330.side26592_sound⟩
def t26593 : Card gx false := ⟨Group330.side26593,Group330.side26593_sound⟩
def t26594 : Card gx false := ⟨Group330.side26594,Group330.side26594_sound⟩
def t26595 : Card gx false := ⟨Group330.side26595,Group330.side26595_sound⟩
def t26603 : Card gx false := ⟨Group330.side26603,Group330.side26603_sound⟩
def t26604 : Card gx false := ⟨Group330.side26604,Group330.side26604_sound⟩
def t26597 : Card gx false := ⟨Group330.side26597,Group330.side26597_sound⟩
def t26598 : Card gx false := ⟨Group330.side26598,Group330.side26598_sound⟩
def t26599 : Card gx false := ⟨Group330.side26599,Group330.side26599_sound⟩
def t26600 : Card gx false := ⟨Group330.side26600,Group330.side26600_sound⟩
def t26601 : Card gx false := ⟨Group330.side26601,Group330.side26601_sound⟩
def t26602 : Card gx false := ⟨Group330.side26602,Group330.side26602_sound⟩
def t26413 : Card gx false := ⟨Group329.side26413,Group329.side26413_sound⟩
def t26414 : Card gx false := ⟨Group329.side26414,Group329.side26414_sound⟩
def t26605 : Card gx false := ⟨Group330.side26605,Group330.side26605_sound⟩
def t26606 : Card gx false := ⟨Group330.side26606,Group330.side26606_sound⟩
def t26607 : Card gx false := ⟨Group330.side26607,Group330.side26607_sound⟩
def t26608 : Card gx false := ⟨Group330.side26608,Group330.side26608_sound⟩
def t26609 : Card gx false := ⟨Group330.side26609,Group330.side26609_sound⟩
def t26610 : Card gx false := ⟨Group330.side26610,Group330.side26610_sound⟩
def t26611 : Card gx false := ⟨Group330.side26611,Group330.side26611_sound⟩
def t26612 : Card gx false := ⟨Group330.side26612,Group330.side26612_sound⟩
def t26613 : Card gx false := ⟨Group330.side26613,Group330.side26613_sound⟩
def t26614 : Card gx false := ⟨Group330.side26614,Group330.side26614_sound⟩
def t26615 : Card gx false := ⟨Group330.side26615,Group330.side26615_sound⟩
def t26616 : Card gx false := ⟨Group330.side26616,Group330.side26616_sound⟩
def t26617 : Card gx false := ⟨Group330.side26617,Group330.side26617_sound⟩
def t26618 : Card gx false := ⟨Group330.side26618,Group330.side26618_sound⟩
def t26619 : Card gx false := ⟨Group330.side26619,Group330.side26619_sound⟩
def t26620 : Card gx false := ⟨Group330.side26620,Group330.side26620_sound⟩
def t26621 : Card gx false := ⟨Group330.side26621,Group330.side26621_sound⟩
def t26622 : Card gx false := ⟨Group330.side26622,Group330.side26622_sound⟩
def t26623 : Card gx false := ⟨Group330.side26623,Group330.side26623_sound⟩
def t26624 : Card gx false := ⟨Group330.side26624,Group330.side26624_sound⟩
def t26625 : Card gx false := ⟨Group330.side26625,Group330.side26625_sound⟩
def t26626 : Card gx false := ⟨Group330.side26626,Group330.side26626_sound⟩
def t26627 : Card gx false := ⟨Group330.side26627,Group330.side26627_sound⟩
def t26628 : Card gx false := ⟨Group330.side26628,Group330.side26628_sound⟩
def t26629 : Card gx false := ⟨Group330.side26629,Group330.side26629_sound⟩
def t26630 : Card gx false := ⟨Group330.side26630,Group330.side26630_sound⟩
def t26631 : Card gx false := ⟨Group330.side26631,Group330.side26631_sound⟩
def t26632 : Card gx false := ⟨Group330.side26632,Group330.side26632_sound⟩
def t26635 : Card gx false := ⟨Group330.side26635,Group330.side26635_sound⟩
def t26637 : Card gx false := ⟨Group330.side26637,Group330.side26637_sound⟩
def t26638 : Card gx false := ⟨Group330.side26638,Group330.side26638_sound⟩
def t26636 : Card gx false := ⟨Group330.side26636,Group330.side26636_sound⟩
def t31081 : Card gy true := ⟨Group376.side31081,Group376.side31081_sound⟩
def t31082 : Card gy true := ⟨Group376.side31082,Group376.side31082_sound⟩
def t31174 : Card gx false := ⟨Group377.side31174,Group377.side31174_sound⟩
def t26641 : Card gx false := ⟨Group330.side26641,Group330.side26641_sound⟩
def t26642 : Card gx false := ⟨Group330.side26642,Group330.side26642_sound⟩
def t26645 : Card gx false := ⟨Group331.side26645,Group331.side26645_sound⟩
def t26646 : Card gx false := ⟨Group331.side26646,Group331.side26646_sound⟩
def t26643 : Card gx false := ⟨Group330.side26643,Group330.side26643_sound⟩
def t26644 : Card gx false := ⟨Group330.side26644,Group330.side26644_sound⟩
def t26438 : Card gx false := ⟨Group329.side26438,Group329.side26438_sound⟩
def t26439 : Card gx false := ⟨Group329.side26439,Group329.side26439_sound⟩
def t26442 : Card gx false := ⟨Group329.side26442,Group329.side26442_sound⟩
def t26443 : Card gx false := ⟨Group329.side26443,Group329.side26443_sound⟩
def t26655 : Card gx false := ⟨Group331.side26655,Group331.side26655_sound⟩
def t26656 : Card gx false := ⟨Group331.side26656,Group331.side26656_sound⟩
def t26657 : Card gx false := ⟨Group331.side26657,Group331.side26657_sound⟩
def t26658 : Card gx false := ⟨Group331.side26658,Group331.side26658_sound⟩
def t31085 : Card gy true := ⟨Group376.side31085,Group376.side31085_sound⟩
def t31088 : Card gy true := ⟨Group376.side31088,Group376.side31088_sound⟩
def t26661 : Card gx false := ⟨Group331.side26661,Group331.side26661_sound⟩
def t31175 : Card gx false := ⟨Group377.side31175,Group377.side31175_sound⟩
def t26496 : Card gx false := ⟨Group329.side26496,Group329.side26496_sound⟩
def t26497 : Card gx false := ⟨Group329.side26497,Group329.side26497_sound⟩
def t26500 : Card gx false := ⟨Group329.side26500,Group329.side26500_sound⟩
def t26501 : Card gx false := ⟨Group329.side26501,Group329.side26501_sound⟩
def t26662 : Card gx false := ⟨Group331.side26662,Group331.side26662_sound⟩
def t26663 : Card gx false := ⟨Group331.side26663,Group331.side26663_sound⟩
def t26530 : Card gx false := ⟨Group330.side26530,Group330.side26530_sound⟩
def t26531 : Card gx false := ⟨Group330.side26531,Group330.side26531_sound⟩
def t26665 : Card gx false := ⟨Group331.side26665,Group331.side26665_sound⟩
def t26666 : Card gx false := ⟨Group331.side26666,Group331.side26666_sound⟩
def t26668 : Card gx false := ⟨Group331.side26668,Group331.side26668_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t26154 t30690)
(.right false 309375000000000000000000000
(.stop 63 t26154 t30691)
(.left false 125000000000000000000000000
(.stop 63 t26157 t30693)
(.stop 63 t26159 t30693))))
(.right false 206250000000000000000000000
(.left false 375000000000000000000000000
(.stop 63 t26160 t30690)
(.stop 63 t26161 t30690))
(.left false 375000000000000000000000000
(.right false 309375000000000000000000000
(.stop 63 t26160 t30691)
(.right true 213750000000000000000000000
(.stop 63 t26160 t30700)
(.stop 95 t26160 t30699)))
(.right false 309375000000000000000000000
(.stop 127 t26161 t30691)
(.right true 213750000000000000000000000
(.stop 63 t26161 t30700)
(.stop 127 t26161 t30699))))))
(.right false 618750000000000000000000000
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t26157 t30703)
(.stop 95 t26157 t30704))
(.right true 213750000000000000000000000
(.stop 63 t26159 t30707)
(.right false 515625000000000000000000000
(.stop 63 t26159 t30705)
(.stop 95 t26159 t30706))))
(.left false 375000000000000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t26160 t30710)
(.stop 63 t26160 t30711))
(.right false 515625000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t26172 t30705)
(.stop 95 t26171 t30705))
(.left true 213750000000000000000000000
(.stop 95 t26172 t30706)
(.stop 95 t26171 t30706))))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26161 t30714)
(.right false 515625000000000000000000000
(.stop 63 t26161 t30712)
(.stop 63 t26161 t30713)))
(.right false 515625000000000000000000000
(.left true 213750000000000000000000000
(.stop 95 t26165 t30705)
(.stop 95 t26164 t30705))
(.left true 213750000000000000000000000
(.stop 95 t26165 t30706)
(.stop 95 t26164 t30706))))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t26157 t30716)
(.right false 721875000000000000000000000
(.stop 63 t26157 t30717)
(.stop 95 t26157 t30718)))
(.right true 213750000000000000000000000
(.stop 63 t26159 t30716)
(.right false 721875000000000000000000000
(.stop 127 t26159 t30717)
(.left false 187500000000000000000000000
(.stop 95 t26179 t30718)
(.stop 95 t26180 t30718)))))
(.left false 375000000000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26160 t30720)
(.stop 95 t26160 t30719))
(.left true 213750000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t26172 t30717)
(.stop 127 t26172 t30718))
(.right false 721875000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t26181 t30717)
(.stop 95 t26182 t30717))
(.left false 312500000000000000000000000
(.stop 95 t26181 t30718)
(.stop 95 t26182 t30718)))))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26161 t30720)
(.left true 213750000000000000000000000
(.stop 63 t26165 t30719)
(.stop 95 t26164 t30719)))
(.left true 213750000000000000000000000
(.right false 721875000000000000000000000
(.stop 127 t26165 t30717)
(.left true 124687500000000000000000000
(.stop 95 t26190 t30718)
(.stop 95 t26189 t30718)))
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t26187 t30717)
(.stop 95 t26188 t30717))
(.left false 437500000000000000000000000
(.stop 95 t26187 t30718)
(.stop 95 t26188 t30718)))))))))
(.right false 412500000000000000000000000
(.left false 750000000000000000000000000
(.right false 206250000000000000000000000
(.left false 625000000000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t26191 t30697)
(.stop 63 t26191 t30698))
(.right false 103125000000000000000000000
(.stop 63 t26194 t30697)
(.stop 95 t26194 t30698)))
(.right false 309375000000000000000000000
(.left false 625000000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t26198 t30691)
(.stop 95 t26197 t30691))
(.left true 213750000000000000000000000
(.stop 63 t26196 t30691)
(.stop 95 t26195 t30691)))
(.left true 213750000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t26198 t30693)
(.right true 213750000000000000000000000
(.stop 63 t26196 t30700)
(.stop 63 t26196 t30699)))
(.left false 625000000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t26197 t30700)
(.stop 95 t26197 t30699))
(.right true 213750000000000000000000000
(.stop 63 t26195 t30700)
(.stop 95 t26195 t30699))))))
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t26201 t30697)
(.stop 95 t26201 t30698))
(.right false 103125000000000000000000000
(.stop 63 t26204 t30697)
(.left true 213750000000000000000000000
(.stop 63 t26206 t30698)
(.stop 63 t26205 t30698))))
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.stop 63 t26203 t30691)
(.stop 63 t26206 t30691))
(.left false 875000000000000000000000000
(.stop 127 t26202 t30691)
(.right true 213750000000000000000000000
(.stop 63 t26205 t30730)
(.stop 95 t26205 t30729))))
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t26203 t30700)
(.stop 95 t26203 t30699))
(.right true 213750000000000000000000000
(.stop 63 t26206 t30700)
(.stop 95 t26206 t30699)))
(.right true 213750000000000000000000000
(.left false 875000000000000000000000000
(.stop 63 t26202 t30700)
(.stop 95 t26205 t30700))
(.left false 875000000000000000000000000
(.stop 95 t26202 t30699)
(.stop 95 t26205 t30699)))))))
(.left false 750000000000000000000000000
(.right false 618750000000000000000000000
(.right true 213750000000000000000000000
(.left false 625000000000000000000000000
(.left true 213750000000000000000000000
(.stop 95 t26198 t30707)
(.right true 124687500000000000000000000
(.stop 63 t26197 t30714)
(.stop 95 t26197 t30747)))
(.left true 213750000000000000000000000
(.stop 95 t26196 t30707)
(.right true 124687500000000000000000000
(.stop 63 t26195 t30714)
(.stop 95 t26195 t30747))))
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t26198 t30705)
(.stop 95 t26196 t30705))
(.left false 625000000000000000000000000
(.stop 95 t26198 t30706)
(.stop 127 t26196 t30706)))
(.left false 625000000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t26197 t30705)
(.stop 95 t26197 t30706))
(.right false 515625000000000000000000000
(.stop 95 t26195 t30705)
(.right true 267187500000000000000000000
(.stop 95 t26195 t30744)
(.stop 95 t26195 t30743))))))
(.right true 213750000000000000000000000
(.left true 213750000000000000000000000
(.left false 625000000000000000000000000
(.stop 95 t26198 t30716)
(.stop 95 t26196 t30716))
(.left false 625000000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26197 t30720)
(.stop 95 t26197 t30719))
(.right true 124687500000000000000000000
(.stop 63 t26195 t30720)
(.stop 95 t26195 t30719))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t31141 t30717)
(.left false 625000000000000000000000000
(.stop 95 t26220 t30718)
(.stop 95 t26210 t30718)))
(.left false 625000000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t26219 t30717)
(.stop 95 t26219 t30718))
(.stop 127 t26209 t30715)))
(.left false 625000000000000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t26197 t30749)
(.stop 95 t26197 t30748))
(.right true 267187500000000000000000000
(.stop 95 t26197 t30751)
(.stop 127 t26197 t30750)))
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t26195 t30749)
(.stop 127 t26195 t30748))
(.right true 267187500000000000000000000
(.stop 95 t26195 t30751)
(.stop 127 t26195 t30750)))))))
(.right false 618750000000000000000000000
(.right true 213750000000000000000000000
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26203 t30714)
(.stop 95 t26203 t30747))
(.right true 124687500000000000000000000
(.stop 63 t26206 t30714)
(.stop 95 t26206 t30747)))
(.left false 875000000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26202 t30714)
(.stop 95 t26202 t30747))
(.right true 124687500000000000000000000
(.stop 63 t26205 t30714)
(.stop 95 t26205 t30747))))
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t26203 t30705)
(.stop 95 t26206 t30705))
(.left true 124687500000000000000000000
(.stop 95 t26227 t30706)
(.left false 875000000000000000000000000
(.stop 95 t26225 t30706)
(.stop 95 t26226 t30706))))
(.right false 515625000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t26202 t30705)
(.right true 267187500000000000000000000
(.stop 95 t26205 t30746)
(.stop 95 t26205 t30745)))
(.left false 875000000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t26202 t30744)
(.stop 95 t26202 t30743))
(.right true 267187500000000000000000000
(.stop 95 t26205 t30744)
(.stop 127 t26205 t30743))))))
(.right true 213750000000000000000000000
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t26203 t30716)
(.stop 127 t26206 t30716))
(.right true 124687500000000000000000000
(.stop 95 t31143 t30720)
(.left false 875000000000000000000000000
(.stop 95 t26202 t30719)
(.stop 95 t26205 t30719))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.stop 127 t26227 t30717)
(.left false 875000000000000000000000000
(.stop 95 t26231 t30718)
(.stop 95 t26232 t30718)))
(.left false 875000000000000000000000000
(.stop 159 t26225 t30715)
(.stop 159 t26226 t30715)))
(.left false 875000000000000000000000000
(.right true 267187500000000000000000000
(.stop 255 t26202 t31142)
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.stop 95 t26229 t30748)
(.stop 95 t26228 t30748))
(.left true 267187500000000000000000000
(.stop 95 t26229 t30750)
(.stop 95 t26228 t30750))))
(.right true 267187500000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t26205 t30749)
(.stop 95 t26205 t30751))
(.left true 267187500000000000000000000
(.stop 159 t26224 t30759)
(.right false 721875000000000000000000000
(.stop 95 t26223 t30748)
(.stop 95 t26223 t30750)))))))))))

theorem tree11_ok : Route.test 92 359 60933210706583 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.right false 206250000000000000000000000
(.stop 63 t26154 t30762)
(.right false 309375000000000000000000000
(.stop 63 t26154 t30763)
(.left false 125000000000000000000000000
(.stop 63 t26157 t30764)
(.stop 63 t26159 t30764))))
(.right false 206250000000000000000000000
(.left false 375000000000000000000000000
(.stop 63 t26160 t30762)
(.right false 103125000000000000000000000
(.stop 47 t26161 t30765)
(.stop 63 t26161 t30766)))
(.left false 375000000000000000000000000
(.right false 309375000000000000000000000
(.stop 63 t26160 t30763)
(.left true 213750000000000000000000000
(.stop 63 t26172 t30764)
(.stop 95 t26171 t30764)))
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t26165 t30763)
(.stop 95 t26164 t30763))
(.left true 213750000000000000000000000
(.stop 95 t26165 t30764)
(.right false 360937500000000000000000000
(.stop 95 t26164 t30771)
(.stop 95 t26164 t30772)))))))
(.right false 618750000000000000000000000
(.left false 250000000000000000000000000
(.right false 515625000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t26157 t30775)
(.left false 187500000000000000000000000
(.stop 95 t26179 t30775)
(.stop 95 t26180 t30775)))
(.left false 125000000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t26241 t30778)
(.stop 95 t26243 t30778))
(.left false 187500000000000000000000000
(.right false 567187500000000000000000000
(.stop 95 t26179 t30785)
(.stop 95 t26179 t30786))
(.left true 213750000000000000000000000
(.stop 95 t26247 t30778)
(.stop 127 t26246 t30778)))))
(.left false 375000000000000000000000000
(.right false 515625000000000000000000000
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t26184 t30775)
(.stop 95 t26183 t30775))
(.left false 312500000000000000000000000
(.stop 95 t26181 t30775)
(.stop 95 t26182 t30775)))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t26184 t30778)
(.left false 312500000000000000000000000
(.stop 95 t26248 t30778)
(.stop 95 t26249 t30778)))
(.left false 312500000000000000000000000
(.stop 159 t26181 t30778)
(.right false 567187500000000000000000000
(.stop 95 t26182 t30785)
(.stop 127 t26182 t30786)))))
(.right false 515625000000000000000000000
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t26190 t30775)
(.stop 95 t26189 t30775))
(.left false 437500000000000000000000000
(.stop 127 t26187 t30775)
(.stop 127 t26188 t30775)))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t26190 t30778)
(.left false 437500000000000000000000000
(.stop 95 t26252 t30778)
(.stop 95 t26253 t30778)))
(.left false 437500000000000000000000000
(.stop 255 t26187 t30778)
(.left true 267187500000000000000000000
(.stop 127 t26251 t30778)
(.stop 127 t26250 t30778)))))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 721875000000000000000000000
(.left false 62500000000000000000000000
(.right false 670312500000000000000000000
(.stop 95 t26241 t30795)
(.stop 95 t26241 t30796))
(.right false 670312500000000000000000000
(.stop 95 t26243 t30795)
(.left true 213750000000000000000000000
(.stop 95 t26257 t30796)
(.stop 95 t26256 t30796))))
(.left false 62500000000000000000000000
(.right false 773437500000000000000000000
(.left false 31250000000000000000000000
(.stop 95 t26258 t31077)
(.stop 95 t26260 t31077))
(.left false 31250000000000000000000000
(.right true 298750000000000000000000000
(.stop 63 t26258 t31144)
(.stop 95 t26258 t31145))
(.right true 298750000000000000000000000
(.stop 63 t26260 t31144)
(.right false 799218750000000000000000000
(.stop 95 t26260 t31146)
(.right true 315937500000000000000000000
(.stop 95 t26260 t31147)
(.left true 213750000000000000000000000
(.stop 95 t31150 t31149)
(.stop 95 t31148 t31149)))))))
(.right false 773437500000000000000000000
(.left true 213750000000000000000000000
(.left false 93750000000000000000000000
(.stop 95 t26268 t31077)
(.stop 127 t26269 t31077))
(.left false 93750000000000000000000000
(.stop 95 t26266 t31077)
(.right true 298750000000000000000000000
(.stop 63 t26267 t31151)
(.stop 127 t26267 t31152))))
(.left true 213750000000000000000000000
(.left false 93750000000000000000000000
(.right true 298750000000000000000000000
(.stop 63 t26268 t31144)
(.right false 799218750000000000000000000
(.stop 95 t26268 t31146)
(.left true 124687500000000000000000000
(.stop 95 t31157 t31156)
(.stop 95 t31155 t31156))))
(.left true 124687500000000000000000000
(.stop 127 t26278 t31078)
(.right true 298750000000000000000000000
(.stop 63 t26277 t31144)
(.right false 799218750000000000000000000
(.stop 95 t26277 t31146)
(.stop 127 t26277 t31156)))))
(.left false 93750000000000000000000000
(.right true 298750000000000000000000000
(.stop 63 t26266 t31144)
(.right false 799218750000000000000000000
(.stop 95 t26266 t31146)
(.right true 315937500000000000000000000
(.stop 95 t26266 t31147)
(.left false 78125000000000000000000000
(.stop 95 t26270 t31149)
(.stop 127 t26271 t31149)))))
(.right true 298750000000000000000000000
(.stop 63 t26267 t31144)
(.right false 799218750000000000000000000
(.stop 127 t26267 t31146)
(.right true 315937500000000000000000000
(.stop 95 t26267 t31147)
(.left false 109375000000000000000000000
(.stop 127 t26272 t31149)
(.right true 327109375000000000000000000
(.stop 95 t26273 t31153)
(.stop 127 t26273 t31154)))))))))))
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.left true 213750000000000000000000000
(.right false 670312500000000000000000000
(.stop 95 t26280 t30795)
(.stop 127 t26280 t30796))
(.right false 670312500000000000000000000
(.stop 95 t26279 t30795)
(.stop 127 t26279 t30796)))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.stop 127 t26284 t30789)
(.right false 670312500000000000000000000
(.stop 95 t26283 t30795)
(.stop 95 t26283 t30796)))
(.right false 670312500000000000000000000
(.stop 127 t26246 t30795)
(.left false 218750000000000000000000000
(.stop 127 t26281 t30796)
(.stop 127 t26282 t30796)))))
(.left false 187500000000000000000000000
(.left true 213750000000000000000000000
(.right false 773437500000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t26299 t31077)
(.left false 156250000000000000000000000
(.stop 95 t26300 t31077)
(.stop 95 t26301 t31077)))
(.left true 124687500000000000000000000
(.right true 298750000000000000000000000
(.stop 63 t26299 t31144)
(.left true 66796875000000000000000000
(.stop 95 t26304 t31145)
(.stop 127 t26302 t31145)))
(.left false 156250000000000000000000000
(.right true 298750000000000000000000000
(.stop 63 t26300 t31144)
(.right false 799218750000000000000000000
(.stop 95 t26300 t31146)
(.stop 127 t26300 t31156)))
(.right true 298750000000000000000000000
(.stop 63 t26301 t31144)
(.right false 799218750000000000000000000
(.stop 95 t26301 t31146)
(.stop 127 t26301 t31156))))))
(.right false 773437500000000000000000000
(.left false 156250000000000000000000000
(.right true 298750000000000000000000000
(.stop 63 t26286 t31151)
(.stop 127 t26286 t31152))
(.right true 298750000000000000000000000
(.stop 63 t26289 t31151)
(.stop 127 t26289 t31152)))
(.left false 156250000000000000000000000
(.right true 298750000000000000000000000
(.stop 63 t26286 t31144)
(.right false 799218750000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t26286 t31158)
(.stop 127 t26286 t31159))
(.right true 315937500000000000000000000
(.stop 95 t26286 t31147)
(.left false 140625000000000000000000000
(.right true 327109375000000000000000000
(.stop 95 t26290 t31153)
(.stop 127 t26290 t31154))
(.stop 159 t31160 t31149)))))
(.right true 298750000000000000000000000
(.stop 95 t26289 t31144)
(.right false 799218750000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t26289 t31158)
(.stop 127 t26289 t31159))
(.right true 315937500000000000000000000
(.stop 95 t26289 t31147)
(.left false 171875000000000000000000000
(.stop 127 t31161 t31149)
(.stop 127 t26297 t31149))))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t26284 t31077)
(.left true 66796875000000000000000000
(.stop 95 t26312 t31078)
(.stop 127 t26311 t31078)))
(.right false 773437500000000000000000000
(.left false 218750000000000000000000000
(.stop 95 t26309 t31077)
(.stop 95 t26310 t31077))
(.left false 218750000000000000000000000
(.right true 298750000000000000000000000
(.stop 63 t26309 t31144)
(.stop 127 t26309 t31145))
(.stop 127 t26310 t31078))))
(.right false 773437500000000000000000000
(.left false 218750000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t26281 t31151)
(.stop 127 t26281 t31152))
(.stop 159 t26282 t31077))
(.left false 218750000000000000000000000
(.right true 298750000000000000000000000
(.stop 95 t26281 t31144)
(.right false 799218750000000000000000000
(.stop 127 t26281 t31146)
(.left true 267187500000000000000000000
(.stop 127 t26306 t31156)
(.stop 127 t26305 t31156))))
(.right true 298750000000000000000000000
(.stop 95 t26282 t31144)
(.stop 159 t26282 t31145))))))))
(.left false 375000000000000000000000000
(.left true 213750000000000000000000000
(.right false 721875000000000000000000000
(.left true 124687500000000000000000000
(.right false 670312500000000000000000000
(.stop 95 t26184 t30795)
(.left false 312500000000000000000000000
(.stop 95 t26317 t30796)
(.stop 95 t26318 t30796)))
(.left false 312500000000000000000000000
(.right false 670312500000000000000000000
(.stop 95 t26248 t30795)
(.stop 95 t26248 t30796))
(.stop 159 t26249 t30789)))
(.left true 124687500000000000000000000
(.left false 312500000000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t26317 t31077)
(.left true 66796875000000000000000000
(.stop 95 t26322 t31078)
(.stop 127 t26321 t31078)))
(.right false 773437500000000000000000000
(.stop 127 t26318 t31077)
(.left true 66796875000000000000000000
(.stop 127 t26324 t31078)
(.stop 95 t26323 t31078))))
(.left false 312500000000000000000000000
(.right false 773437500000000000000000000
(.stop 127 t26248 t31077)
(.left true 173671875000000000000000000
(.stop 127 t26320 t31078)
(.stop 127 t26319 t31078)))
(.right false 773437500000000000000000000
(.stop 127 t26249 t31077)
(.stop 159 t26249 t31078)))))
(.right false 721875000000000000000000000
(.left false 312500000000000000000000000
(.right false 670312500000000000000000000
(.stop 127 t26181 t30795)
(.left false 281250000000000000000000000
(.stop 127 t26313 t30796)
(.stop 127 t26314 t30796)))
(.right false 670312500000000000000000000
(.stop 127 t26182 t30795)
(.stop 159 t26182 t30796)))
(.left false 312500000000000000000000000
(.right false 773437500000000000000000000
(.left false 281250000000000000000000000
(.stop 127 t26313 t31077)
(.stop 127 t26314 t31077))
(.left false 281250000000000000000000000
(.stop 127 t26313 t31078)
(.stop 127 t26314 t31078)))
(.left true 267187500000000000000000000
(.right false 773437500000000000000000000
(.stop 127 t26316 t31077)
(.stop 127 t26316 t31078))
(.stop 191 t26315 t30791)))))
(.left true 213750000000000000000000000
(.right false 721875000000000000000000000
(.left true 124687500000000000000000000
(.left true 66796875000000000000000000
(.stop 95 t26329 t30789)
(.stop 127 t26328 t30789))
(.left false 437500000000000000000000000
(.stop 127 t26252 t30789)
(.stop 127 t26253 t30789)))
(.left true 124687500000000000000000000
(.left true 66796875000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t26329 t31077)
(.left false 437500000000000000000000000
(.stop 127 t26332 t31078)
(.stop 127 t26333 t31078)))
(.right false 773437500000000000000000000
(.stop 127 t26328 t31077)
(.left false 437500000000000000000000000
(.stop 95 t26330 t31078)
(.stop 95 t26331 t31078))))
(.left false 437500000000000000000000000
(.right false 773437500000000000000000000
(.stop 127 t26252 t31077)
(.stop 127 t26252 t31078))
(.right false 773437500000000000000000000
(.stop 127 t26253 t31077)
(.stop 127 t26253 t31078)))))
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.left true 267187500000000000000000000
(.stop 159 t26326 t30789)
(.stop 159 t26325 t30789))
(.left true 267187500000000000000000000
(.stop 127 t26251 t30789)
(.stop 159 t26250 t30789)))
(.left false 437500000000000000000000000
(.left true 267187500000000000000000000
(.stop 159 t26326 t30791)
(.stop 159 t26325 t30791))
(.left true 267187500000000000000000000
(.stop 159 t26251 t30791)
(.stop 159 t26250 t30791)))))))))
(.right false 412500000000000000000000000
(.left false 750000000000000000000000000
(.right false 206250000000000000000000000
(.left false 625000000000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t26191 t30765)
(.stop 95 t26191 t30766))
(.right false 103125000000000000000000000
(.stop 63 t26194 t30765)
(.left true 213750000000000000000000000
(.stop 63 t26196 t30766)
(.stop 63 t26195 t30766))))
(.right false 309375000000000000000000000
(.left false 625000000000000000000000000
(.left true 213750000000000000000000000
(.stop 63 t26198 t30763)
(.stop 95 t26197 t30763))
(.left true 213750000000000000000000000
(.stop 95 t26196 t30763)
(.right false 257812500000000000000000000
(.stop 95 t26195 t30769)
(.stop 95 t26195 t30770))))
(.left true 213750000000000000000000000
(.left false 625000000000000000000000000
(.stop 127 t26198 t30764)
(.left true 124687500000000000000000000
(.stop 63 t26210 t30764)
(.stop 95 t26209 t30764)))
(.left false 625000000000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t26197 t30771)
(.stop 95 t26197 t30772))
(.right false 360937500000000000000000000
(.stop 95 t26195 t30771)
(.stop 127 t26195 t30772))))))
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.right false 103125000000000000000000000
(.stop 95 t26201 t30765)
(.left true 213750000000000000000000000
(.stop 63 t26203 t30766)
(.stop 95 t26202 t30766)))
(.right false 103125000000000000000000000
(.stop 95 t26204 t30765)
(.left true 213750000000000000000000000
(.stop 63 t26206 t30766)
(.stop 95 t26205 t30766))))
(.right false 309375000000000000000000000
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t26203 t30763)
(.stop 95 t26206 t30763))
(.left false 875000000000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t26202 t30769)
(.stop 95 t26202 t30770))
(.right false 257812500000000000000000000
(.stop 95 t26205 t30769)
(.stop 95 t26205 t30770))))
(.left true 213750000000000000000000000
(.left false 875000000000000000000000000
(.left true 124687500000000000000000000
(.stop 63 t26231 t30764)
(.stop 95 t26225 t30764))
(.left true 124687500000000000000000000
(.stop 63 t26232 t30764)
(.stop 95 t26226 t30764)))
(.left false 875000000000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t26202 t30771)
(.stop 127 t26202 t30772))
(.right false 360937500000000000000000000
(.stop 127 t26205 t30771)
(.stop 191 t26205 t30772)))))))
(.left false 750000000000000000000000000
(.right false 618750000000000000000000000
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 625000000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t26220 t30775)
(.stop 95 t26219 t30775))
(.left true 124687500000000000000000000
(.stop 95 t26210 t30775)
(.stop 95 t26209 t30775)))
(.left false 625000000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t26220 t30778)
(.stop 127 t26219 t30778))
(.left true 124687500000000000000000000
(.stop 95 t26210 t30778)
(.stop 127 t26209 t30778))))
(.right false 515625000000000000000000000
(.left false 625000000000000000000000000
(.right false 464062500000000000000000000
(.stop 127 t26197 t30783)
(.left true 267187500000000000000000000
(.stop 127 t26215 t30784)
(.stop 127 t26213 t30784)))
(.left true 267187500000000000000000000
(.stop 191 t26218 t30775)
(.right false 464062500000000000000000000
(.stop 127 t26217 t30783)
(.stop 127 t26217 t30784))))
(.left false 625000000000000000000000000
(.left true 267187500000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t26340 t30778)
(.stop 127 t26341 t30778))
(.left false 562500000000000000000000000
(.stop 127 t26338 t30778)
(.stop 159 t26339 t30778)))
(.left true 267187500000000000000000000
(.stop 319 t26218 t30778)
(.right false 567187500000000000000000000
(.stop 159 t26217 t30785)
(.stop 159 t26217 t30786))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.left false 625000000000000000000000000
(.left true 66796875000000000000000000
(.stop 95 t26353 t30789)
(.stop 127 t26352 t30789))
(.left true 66796875000000000000000000
(.stop 95 t26355 t30789)
(.stop 95 t26354 t30789)))
(.left false 625000000000000000000000000
(.left true 66796875000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t26353 t31077)
(.left false 562500000000000000000000000
(.stop 127 t26356 t31078)
(.left true 34511718750000000000000000
(.stop 95 t31163 t31078)
(.stop 95 t31162 t31078))))
(.right false 773437500000000000000000000
(.stop 95 t26352 t31077)
(.stop 127 t26352 t31078)))
(.left true 66796875000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t26355 t31077)
(.left true 34511718750000000000000000
(.stop 95 t26359 t31078)
(.stop 95 t26358 t31078)))
(.right false 773437500000000000000000000
(.stop 95 t26354 t31077)
(.stop 95 t26354 t31078)))))
(.left false 625000000000000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t26346 t30789)
(.stop 127 t26347 t30789))
(.left true 173671875000000000000000000
(.stop 127 t26349 t30791)
(.stop 127 t26348 t30791)))
(.right false 721875000000000000000000000
(.left true 173671875000000000000000000
(.stop 127 t26351 t30789)
(.stop 127 t26350 t30789))
(.left true 173671875000000000000000000
(.stop 127 t26351 t30791)
(.stop 127 t26350 t30791)))))
(.left false 625000000000000000000000000
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t26340 t30789)
(.stop 127 t26341 t30789))
(.left false 562500000000000000000000000
(.stop 159 t26338 t30789)
(.stop 159 t26339 t30789)))
(.left true 267187500000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t26340 t30791)
(.stop 159 t26341 t30791))
(.left false 562500000000000000000000000
(.stop 127 t26338 t30791)
(.stop 127 t26339 t30791))))
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.left true 244921875000000000000000000
(.stop 127 t26345 t30789)
(.stop 159 t26344 t30789))
(.left false 687500000000000000000000000
(.stop 159 t26342 t30789)
(.stop 159 t26343 t30789)))
(.left true 267187500000000000000000000
(.stop 255 t26218 t30791)
(.stop 159 t26217 t30791))))))
(.right false 618750000000000000000000000
(.left true 213750000000000000000000000
(.right false 515625000000000000000000000
(.left false 875000000000000000000000000
(.left true 124687500000000000000000000
(.stop 95 t26231 t30775)
(.stop 95 t26225 t30775))
(.left true 124687500000000000000000000
(.stop 95 t26232 t30775)
(.stop 95 t26226 t30775)))
(.left true 124687500000000000000000000
(.left false 875000000000000000000000000
(.stop 95 t26231 t30778)
(.stop 95 t26232 t30778))
(.left false 875000000000000000000000000
(.stop 127 t26225 t30778)
(.stop 127 t26226 t30778))))
(.right false 515625000000000000000000000
(.left false 875000000000000000000000000
(.left true 267187500000000000000000000
(.stop 255 t26229 t30775)
(.right false 464062500000000000000000000
(.stop 127 t26228 t30783)
(.stop 159 t26228 t30784)))
(.left true 267187500000000000000000000
(.right false 464062500000000000000000000
(.stop 127 t26224 t30783)
(.stop 127 t26224 t30784))
(.right false 464062500000000000000000000
(.stop 127 t26223 t30783)
(.stop 159 t26223 t30784))))
(.left false 875000000000000000000000000
(.left true 267187500000000000000000000
(.stop 191 t26229 t30778)
(.right false 567187500000000000000000000
(.stop 159 t26228 t30785)
(.stop 159 t26228 t30786)))
(.left true 267187500000000000000000000
(.stop 191 t26224 t30778)
(.right false 567187500000000000000000000
(.stop 159 t26223 t30785)
(.stop 159 t26223 t30786))))))
(.left true 213750000000000000000000000
(.left true 124687500000000000000000000
(.right false 721875000000000000000000000
(.left false 875000000000000000000000000
(.left true 66796875000000000000000000
(.stop 95 t26363 t30789)
(.stop 95 t26362 t30789))
(.left true 66796875000000000000000000
(.stop 95 t26365 t30789)
(.stop 95 t26364 t30789)))
(.left false 875000000000000000000000000
(.left true 66796875000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t26363 t31077)
(.left true 34511718750000000000000000
(.stop 127 t26367 t31078)
(.stop 95 t26366 t31078)))
(.stop 127 t26362 t30791))
(.left true 66796875000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t26365 t31077)
(.left true 34511718750000000000000000
(.stop 127 t26369 t31078)
(.stop 95 t26368 t31078)))
(.stop 127 t26364 t30791))))
(.left false 875000000000000000000000000
(.right false 721875000000000000000000000
(.left true 173671875000000000000000000
(.stop 95 t26361 t30789)
(.stop 127 t26360 t30789))
(.left true 173671875000000000000000000
(.stop 95 t26361 t30791)
(.stop 127 t26360 t30791)))
(.right false 721875000000000000000000000
(.stop 159 t26226 t30789)
(.left true 173671875000000000000000000
(.stop 95 t31165 t30791)
(.stop 127 t31164 t30791)))))
(.left false 875000000000000000000000000
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.stop 255 t26229 t30789)
(.stop 191 t26228 t30789))
(.left true 267187500000000000000000000
(.stop 159 t26229 t30791)
(.stop 159 t26228 t30791)))
(.right false 721875000000000000000000000
(.left true 267187500000000000000000000
(.stop 191 t26224 t30789)
(.stop 191 t26223 t30789))
(.left true 267187500000000000000000000
(.stop 159 t26224 t30791)
(.stop 159 t26223 t30791)))))))))

theorem tree10_ok : Route.test 92 359 60933210706583 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1463750000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t26370 t30690)
(.stop 63 t26371 t30690))
(.left false 125000000000000000000000000
(.right false 309375000000000000000000000
(.stop 63 t26370 t30691)
(.left true 358671875000000000000000000
(.stop 63 t26372 t30693)
(.stop 47 t26373 t30693)))
(.left true 358671875000000000000000000
(.right false 309375000000000000000000000
(.stop 47 t26374 t30691)
(.stop 63 t26374 t30693))
(.right false 309375000000000000000000000
(.stop 47 t26375 t30691)
(.stop 63 t26375 t30693)))))
(.left true 948046875000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t31166 t30690)
(.left false 125000000000000000000000000
(.stop 47 t26378 t30928)
(.stop 47 t26380 t30928)))
(.left false 125000000000000000000000000
(.stop 31 t26381 t30931)
(.stop 31 t26383 t30931))))
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.stop 47 t26384 t30690)
(.stop 63 t26385 t30690))
(.left true 358671875000000000000000000
(.stop 63 t26390 t30690)
(.stop 95 t26391 t30690)))
(.left false 375000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t26384 t30691)
(.stop 63 t26385 t30691))
(.left true 358671875000000000000000000
(.stop 95 t26384 t30693)
(.left true 450761718750000000000000000
(.stop 95 t26386 t30693)
(.stop 63 t26387 t30693))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t26390 t30691)
(.left true 450761718750000000000000000
(.stop 63 t26392 t30691)
(.stop 63 t26393 t30691)))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t26390 t30700)
(.stop 95 t26390 t30699))
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.stop 63 t26392 t30700)
(.stop 95 t26392 t30699))
(.stop 95 t26393 t30693))))))
(.left true 948046875000000000000000000
(.left false 375000000000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t26396 t30690)
(.left true 745449218750000000000000000
(.stop 47 t26397 t30928)
(.stop 47 t26398 t30928)))
(.right false 206250000000000000000000000
(.stop 63 t31167 t30690)
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.stop 47 t26399 t30691)
(.stop 63 t26399 t30693))
(.stop 47 t26400 t30928))))
(.left false 375000000000000000000000000
(.stop 47 t26401 t30931)
(.stop 47 t26461 t30931)))))
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t26372 t30703)
(.right true 213750000000000000000000000
(.stop 47 t26372 t30711)
(.stop 63 t26372 t30706)))
(.right false 515625000000000000000000000
(.stop 63 t26373 t30703)
(.left true 450761718750000000000000000
(.stop 63 t26404 t30704)
(.stop 63 t26405 t30704))))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t26374 t30707)
(.right false 515625000000000000000000000
(.stop 63 t26374 t30705)
(.stop 95 t26374 t30706)))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t26376 t30703)
(.stop 63 t26377 t30703))
(.left true 450761718750000000000000000
(.right true 213750000000000000000000000
(.stop 47 t26376 t30711)
(.stop 63 t26376 t30706))
(.stop 95 t26377 t30704)))))
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t26372 t30716)
(.right false 721875000000000000000000000
(.stop 63 t26372 t30717)
(.stop 95 t26372 t30718)))
(.right true 213750000000000000000000000
(.stop 63 t26373 t30716)
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t26404 t30717)
(.stop 63 t26405 t30717))
(.left true 450761718750000000000000000
(.stop 95 t26404 t30718)
(.stop 63 t26405 t30718)))))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t26374 t30716)
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t26407 t30717)
(.stop 95 t26408 t30717))
(.left false 187500000000000000000000000
(.stop 95 t26407 t30718)
(.stop 95 t26408 t30718))))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t26376 t30716)
(.stop 63 t26377 t30716))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 95 t26376 t30717)
(.left false 187500000000000000000000000
(.stop 63 t26415 t30718)
(.stop 95 t26416 t30718)))
(.right false 721875000000000000000000000
(.stop 95 t26377 t30717)
(.left false 187500000000000000000000000
(.stop 63 t26409 t30718)
(.stop 63 t26410 t30718))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.left true 745449218750000000000000000
(.stop 47 t26417 t30950)
(.stop 47 t26419 t30950))
(.left true 745449218750000000000000000
(.stop 63 t26420 t30950)
(.stop 47 t26421 t30950)))
(.left false 125000000000000000000000000
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 47 t26417 t31168)
(.stop 63 t26417 t31169))
(.stop 47 t26419 t30954))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 63 t26420 t31168)
(.left false 187500000000000000000000000
(.stop 47 t26425 t31169)
(.stop 63 t26426 t31169)))
(.stop 47 t26421 t30954))))
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.stop 31 t26381 t30950)
(.stop 31 t26383 t30950))
(.left false 125000000000000000000000000
(.stop 47 t26381 t30954)
(.stop 47 t26383 t30954)))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t26384 t30710)
(.stop 63 t26384 t30711))
(.right false 515625000000000000000000000
(.stop 95 t26384 t30705)
(.left false 312500000000000000000000000
(.stop 95 t26427 t30706)
(.stop 95 t26428 t30706))))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t26386 t30707)
(.stop 63 t26387 t30707))
(.right false 515625000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t26429 t30705)
(.stop 95 t31170 t30705))
(.left false 312500000000000000000000000
(.stop 95 t26429 t30706)
(.left true 450761718750000000000000000
(.stop 95 t26389 t30706)
(.stop 63 t26430 t30706))))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26390 t30714)
(.stop 95 t26390 t30747))
(.left true 450761718750000000000000000
(.right false 515625000000000000000000000
(.stop 63 t26392 t30710)
(.stop 95 t26392 t30711))
(.right false 515625000000000000000000000
(.stop 63 t26393 t30710)
(.stop 63 t26393 t30711))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t26390 t30705)
(.left false 437500000000000000000000000
(.stop 95 t26432 t30706)
(.stop 95 t26433 t30706)))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t26392 t30705)
(.stop 95 t26393 t30705))
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 95 t26434 t30706)
(.stop 95 t26435 t30706))
(.left false 437500000000000000000000000
(.stop 63 t26394 t30706)
(.stop 95 t26395 t30706)))))))
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26384 t30720)
(.stop 95 t26384 t30719))
(.left false 312500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t26427 t30717)
(.stop 95 t26427 t30718))
(.right false 721875000000000000000000000
(.stop 95 t26428 t30717)
(.stop 127 t26428 t30718))))
(.right true 213750000000000000000000000
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t26388 t30716)
(.stop 63 t26431 t30716))
(.left true 450761718750000000000000000
(.stop 95 t26389 t30716)
(.stop 63 t26430 t30716)))
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 95 t26388 t30717)
(.stop 95 t26388 t30718))
(.right false 721875000000000000000000000
(.stop 63 t26431 t30717)
(.stop 95 t26431 t30718)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 95 t26389 t30717)
(.stop 95 t26389 t30718))
(.right false 721875000000000000000000000
(.stop 95 t26430 t30717)
(.stop 95 t26430 t30718))))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26390 t30720)
(.stop 95 t26390 t30719))
(.right true 124687500000000000000000000
(.stop 63 t26391 t30720)
(.left true 450761718750000000000000000
(.stop 95 t26392 t30719)
(.stop 95 t26393 t30719))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t26432 t30717)
(.stop 95 t26433 t30717))
(.left false 437500000000000000000000000
(.stop 127 t26432 t30718)
(.stop 127 t26433 t30718)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t26434 t30717)
(.stop 95 t26435 t30717))
(.left false 437500000000000000000000000
(.stop 127 t26434 t30718)
(.stop 127 t26435 t30718)))
(.left false 437500000000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t26394 t30717)
(.stop 95 t26394 t30718))
(.right false 721875000000000000000000000
(.stop 95 t26395 t30717)
(.stop 95 t26395 t30718))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 47 t26397 t30703)
(.stop 63 t26397 t30704))
(.stop 47 t26398 t30950))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 95 t26399 t30703)
(.left false 437500000000000000000000000
(.stop 63 t26454 t30704)
(.stop 63 t26455 t30704)))
(.stop 63 t26400 t30950)))
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.left false 312500000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t26452 t31168)
(.stop 63 t26452 t31169))
(.right true 213750000000000000000000000
(.stop 47 t26453 t30716)
(.stop 127 t26453 t30715)))
(.stop 63 t26398 t30954))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t26454 t30716)
(.stop 63 t26455 t30716))
(.left false 437500000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t26454 t30717)
(.stop 63 t26454 t30718))
(.right false 721875000000000000000000000
(.stop 63 t26455 t30717)
(.stop 95 t26455 t30718))))
(.left false 437500000000000000000000000
(.stop 63 t26456 t30954)
(.stop 63 t26457 t30954)))))
(.left false 375000000000000000000000000
(.right false 618750000000000000000000000
(.stop 47 t26401 t30950)
(.stop 47 t26401 t30954))
(.right false 618750000000000000000000000
(.stop 47 t26461 t30950)
(.left true 1187480468750000000000000000
(.stop 47 t26402 t30954)
(.stop 31 t26403 t30954))))))))
(.left true 2937187500000000000000000000
(.left false 250000000000000000000000000
(.right false 412500000000000000000000000
(.left true 2126796875000000000000000000
(.stop 31 t26462 t30931)
(.stop 23 t26463 t30931))
(.left true 2126796875000000000000000000
(.stop 31 t26462 t30976)
(.stop 23 t26463 t30976)))
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.stop 31 t26465 t30931)
(.left false 375000000000000000000000000
(.stop 31 t26466 t30976)
(.stop 31 t26467 t30976)))
(.right false 412500000000000000000000000
(.stop 23 t26468 t30931)
(.stop 23 t26468 t30976))))
(.left false 250000000000000000000000000
(.left true 3894921875000000000000000000
(.stop 23 t26469 t30980)
(.stop 15 t26471 t30980))
(.left true 3894921875000000000000000000
(.stop 23 t26472 t30980)
(.stop 23 t26473 t30980)))))
(.left true 1463750000000000000000000000
(.left false 750000000000000000000000000
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 625000000000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t26474 t30690)
(.right false 103125000000000000000000000
(.stop 63 t26475 t30697)
(.stop 63 t26475 t30698)))
(.left true 358671875000000000000000000
(.stop 127 t26478 t30690)
(.right false 103125000000000000000000000
(.stop 63 t26479 t30697)
(.stop 95 t26479 t30698))))
(.left false 625000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t26474 t30691)
(.left true 450761718750000000000000000
(.stop 95 t26476 t30691)
(.stop 95 t26477 t30691)))
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t26474 t30700)
(.stop 95 t26474 t30699))
(.right true 213750000000000000000000000
(.stop 95 t26475 t30700)
(.left true 450761718750000000000000000
(.stop 95 t26476 t30699)
(.stop 95 t26477 t30699)))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.stop 191 t26478 t30691)
(.right true 213750000000000000000000000
(.stop 95 t26479 t30730)
(.left true 450761718750000000000000000
(.stop 95 t26480 t30729)
(.stop 95 t26481 t30729))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t26478 t30700)
(.left true 450761718750000000000000000
(.stop 95 t26480 t30700)
(.stop 95 t26481 t30700)))
(.left true 358671875000000000000000000
(.stop 95 t26478 t30699)
(.left true 450761718750000000000000000
(.stop 95 t26480 t30699)
(.stop 95 t26481 t30699)))))))
(.left true 948046875000000000000000000
(.left false 625000000000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.stop 47 t26484 t30690)
(.stop 47 t26485 t30690))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.stop 63 t26484 t30691)
(.stop 95 t26484 t30693))
(.stop 63 t26485 t30928)))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.stop 63 t26488 t30690)
(.stop 47 t26489 t30690))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.stop 95 t26488 t30691)
(.right true 213750000000000000000000000
(.stop 63 t26488 t30700)
(.stop 95 t26488 t30699)))
(.right false 309375000000000000000000000
(.stop 47 t26489 t30691)
(.stop 63 t26489 t30693)))))
(.left false 625000000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t26492 t30931)
(.stop 31 t26493 t30931))
(.left true 1187480468750000000000000000
(.right false 206250000000000000000000000
(.stop 47 t26494 t30690)
(.stop 47 t26494 t30928))
(.stop 31 t26495 t30931)))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26474 t30714)
(.stop 95 t26474 t30747))
(.right true 124687500000000000000000000
(.stop 63 t26475 t30714)
(.right false 515625000000000000000000000
(.stop 95 t26475 t30712)
(.stop 95 t26475 t30713))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t26474 t30705)
(.right true 267187500000000000000000000
(.stop 95 t26474 t30744)
(.stop 127 t26474 t30743)))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t26476 t30705)
(.stop 95 t26477 t30705))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 95 t26498 t30706)
(.stop 95 t26499 t30706))
(.left false 562500000000000000000000000
(.stop 95 t26482 t30706)
(.stop 95 t26483 t30706))))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26478 t30714)
(.stop 95 t26478 t30747))
(.right true 124687500000000000000000000
(.stop 95 t26479 t30714)
(.right false 515625000000000000000000000
(.stop 95 t26479 t30712)
(.stop 95 t26479 t30713))))
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.stop 127 t26478 t30705)
(.left true 450761718750000000000000000
(.stop 95 t26480 t30705)
(.stop 95 t26481 t30705)))
(.left true 358671875000000000000000000
(.stop 127 t26478 t30706)
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.stop 95 t26480 t30744)
(.stop 127 t26480 t30743))
(.left false 687500000000000000000000000
(.stop 95 t26502 t30706)
(.stop 95 t26503 t30706)))))))
(.left false 625000000000000000000000000
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26474 t30720)
(.stop 95 t26474 t30719))
(.right true 124687500000000000000000000
(.stop 95 t26475 t30720)
(.left true 450761718750000000000000000
(.stop 95 t26476 t30719)
(.stop 95 t26477 t30719))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t26474 t30749)
(.stop 127 t26474 t30748))
(.right true 267187500000000000000000000
(.stop 127 t26474 t30751)
(.stop 127 t26474 t30750)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t26498 t30717)
(.stop 95 t26499 t30717))
(.left false 562500000000000000000000000
(.stop 127 t26498 t30718)
(.stop 127 t26499 t30718)))
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t26482 t30717)
(.stop 95 t26483 t30717))
(.left false 562500000000000000000000000
(.stop 95 t26482 t30718)
(.stop 95 t26483 t30718))))))
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t26478 t30720)
(.stop 95 t26479 t30720))
(.left true 358671875000000000000000000
(.stop 95 t26478 t30719)
(.left true 450761718750000000000000000
(.stop 95 t26480 t30719)
(.stop 95 t26481 t30719))))
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 255 t26478 t31142)
(.right false 721875000000000000000000000
(.stop 127 t26478 t30748)
(.stop 127 t26478 t30750)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t26480 t30749)
(.stop 127 t26480 t30748))
(.right true 267187500000000000000000000
(.stop 127 t26480 t30751)
(.stop 127 t26480 t30750)))
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t26502 t30717)
(.stop 95 t26503 t30717))
(.right true 267187500000000000000000000
(.stop 127 t26481 t30751)
(.left false 687500000000000000000000000
(.stop 95 t26502 t30750)
(.stop 95 t26503 t30750)))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t26484 t30710)
(.stop 63 t26484 t30711))
(.right false 515625000000000000000000000
(.stop 95 t26484 t30705)
(.stop 95 t26484 t30706)))
(.right false 515625000000000000000000000
(.stop 47 t26485 t30703)
(.stop 63 t26485 t30704)))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.right false 515625000000000000000000000
(.stop 95 t26488 t30710)
(.stop 95 t26488 t30711))
(.right false 515625000000000000000000000
(.stop 95 t26488 t30705)
(.left false 687500000000000000000000000
(.stop 95 t26490 t30706)
(.stop 95 t26491 t30706))))
(.right true 213750000000000000000000000
(.stop 63 t26489 t30707)
(.right false 515625000000000000000000000
(.stop 63 t26489 t30705)
(.stop 63 t26489 t30706)))))
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26484 t30720)
(.stop 95 t26484 t30719))
(.left false 562500000000000000000000000
(.right false 721875000000000000000000000
(.stop 63 t26486 t30717)
(.stop 95 t26486 t30718))
(.right false 721875000000000000000000000
(.stop 95 t26487 t30717)
(.stop 95 t26487 t30718))))
(.right true 213750000000000000000000000
(.stop 63 t26485 t30716)
(.left false 562500000000000000000000000
(.stop 63 t26506 t30715)
(.stop 63 t26507 t30715))))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.right true 124687500000000000000000000
(.stop 63 t26488 t30720)
(.stop 95 t26488 t30719))
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t26490 t30717)
(.stop 95 t26491 t30717))
(.left false 687500000000000000000000000
(.stop 95 t26490 t30718)
(.stop 95 t26491 t30718))))
(.right true 213750000000000000000000000
(.stop 95 t26489 t30716)
(.left false 687500000000000000000000000
(.stop 63 t26508 t30715)
(.stop 95 t26509 t30715))))))
(.left false 625000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t26492 t30950)
(.stop 31 t26493 t30950))
(.left true 1187480468750000000000000000
(.stop 47 t26492 t30954)
(.stop 31 t26493 t30954)))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t26494 t30950)
(.stop 31 t26495 t30950))
(.left true 1187480468750000000000000000
(.stop 47 t26494 t30954)
(.stop 31 t26495 t30954)))))))
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.right false 103125000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t26520 t30697)
(.stop 63 t31171 t30697))
(.left true 358671875000000000000000000
(.stop 63 t26520 t30698)
(.left true 450761718750000000000000000
(.stop 63 t26521 t30698)
(.stop 63 t26522 t30698))))
(.right false 103125000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t26525 t30697)
(.stop 95 t31172 t30697))
(.left true 358671875000000000000000000
(.stop 95 t26525 t30698)
(.left true 450761718750000000000000000
(.stop 95 t26526 t30698)
(.stop 95 t26527 t30698)))))
(.left false 875000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 63 t26520 t30730)
(.stop 95 t26520 t30729))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t26521 t30730)
(.stop 63 t26522 t30730))
(.left true 450761718750000000000000000
(.stop 95 t26521 t30729)
(.stop 95 t26522 t30729))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t26520 t30700)
(.left true 450761718750000000000000000
(.stop 95 t26521 t30700)
(.stop 95 t26522 t30700)))
(.left true 358671875000000000000000000
(.stop 95 t26520 t30699)
(.left true 450761718750000000000000000
(.stop 95 t26521 t30699)
(.stop 95 t26522 t30699)))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right true 213750000000000000000000000
(.stop 95 t26525 t30730)
(.stop 95 t26525 t30729))
(.right true 213750000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t26526 t30730)
(.stop 95 t26527 t30730))
(.left true 450761718750000000000000000
(.stop 95 t26526 t30729)
(.stop 95 t26527 t30729))))
(.right true 213750000000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t26525 t30700)
(.right true 124687500000000000000000000
(.stop 95 t31172 t30742)
(.stop 95 t31172 t30741)))
(.left true 358671875000000000000000000
(.stop 95 t26525 t30699)
(.left true 450761718750000000000000000
(.stop 95 t26526 t30699)
(.stop 127 t26527 t30699)))))))
(.left true 948046875000000000000000000
(.left false 875000000000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.stop 63 t26538 t30697)
(.stop 63 t26538 t30698))
(.stop 63 t26555 t30690))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.left false 812500000000000000000000000
(.stop 63 t26539 t30691)
(.stop 63 t26540 t30691))
(.stop 63 t26555 t30691))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.stop 95 t26538 t30700)
(.stop 95 t26538 t30699))
(.stop 95 t26555 t30693))))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.stop 63 t26667 t30697)
(.stop 95 t26667 t30698))
(.left false 937500000000000000000000000
(.stop 63 t26545 t30690)
(.stop 63 t26546 t30690)))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.left false 937500000000000000000000000
(.stop 95 t26543 t30691)
(.stop 95 t26544 t30691))
(.left false 937500000000000000000000000
(.stop 63 t26545 t30691)
(.stop 63 t26546 t30691)))
(.left true 745449218750000000000000000
(.right true 213750000000000000000000000
(.stop 127 t26667 t30700)
(.stop 127 t26667 t30699))
(.left false 937500000000000000000000000
(.stop 63 t26545 t30693)
(.stop 95 t26546 t30693))))))
(.left false 875000000000000000000000000
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t26547 t30690)
(.stop 31 t26548 t30690))
(.left true 1187480468750000000000000000
(.stop 47 t26547 t30928)
(.stop 31 t26548 t30928)))
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.stop 63 t26664 t30690)
(.stop 47 t26553 t30690))
(.left true 1187480468750000000000000000
(.left false 937500000000000000000000000
(.stop 47 t26551 t30928)
(.stop 63 t26552 t30928))
(.stop 47 t26553 t30928))))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.right true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right true 124687500000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t26520 t30714)
(.left true 450761718750000000000000000
(.stop 95 t26521 t30714)
(.stop 95 t26522 t30714)))
(.left true 358671875000000000000000000
(.stop 127 t26520 t30747)
(.right false 515625000000000000000000000
(.stop 95 t31171 t30712)
(.stop 95 t31171 t30713))))
(.right true 124687500000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t26525 t30714)
(.left true 450761718750000000000000000
(.stop 95 t26526 t30714)
(.stop 95 t26527 t30714)))
(.left true 358671875000000000000000000
(.stop 127 t26525 t30747)
(.right false 515625000000000000000000000
(.stop 127 t31172 t30712)
(.stop 127 t31172 t30713)))))
(.left false 875000000000000000000000000
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.stop 127 t26520 t30705)
(.left true 450761718750000000000000000
(.stop 127 t26521 t30705)
(.stop 127 t26522 t30705)))
(.left true 358671875000000000000000000
(.stop 127 t26520 t30706)
(.left true 450761718750000000000000000
(.stop 127 t26521 t30706)
(.right true 267187500000000000000000000
(.stop 95 t26522 t30744)
(.stop 127 t26522 t30743)))))
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.stop 127 t26525 t30705)
(.left true 450761718750000000000000000
(.stop 127 t26526 t30705)
(.stop 127 t26527 t30705)))
(.left true 358671875000000000000000000
(.stop 127 t26525 t30706)
(.left true 450761718750000000000000000
(.stop 127 t26526 t30706)
(.right true 267187500000000000000000000
(.stop 95 t26527 t30744)
(.stop 127 t26527 t30743)))))))
(.right true 213750000000000000000000000
(.left false 875000000000000000000000000
(.right true 124687500000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t26520 t30720)
(.stop 95 t31171 t30720))
(.left true 358671875000000000000000000
(.stop 95 t26520 t30719)
(.left true 450761718750000000000000000
(.stop 95 t26521 t30719)
(.stop 127 t26522 t30719))))
(.right true 124687500000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t26525 t30720)
(.left true 450761718750000000000000000
(.stop 95 t26526 t30720)
(.stop 95 t26527 t30720)))
(.left true 358671875000000000000000000
(.stop 95 t26525 t30719)
(.left true 450761718750000000000000000
(.stop 95 t26526 t30719)
(.stop 127 t26527 t30719)))))
(.left false 875000000000000000000000000
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 159 t26520 t31142)
(.right false 721875000000000000000000000
(.stop 127 t26520 t30748)
(.stop 127 t26520 t30750)))
(.left true 450761718750000000000000000
(.right true 267187500000000000000000000
(.right false 721875000000000000000000000
(.stop 95 t26521 t30749)
(.stop 95 t26521 t30751))
(.right false 721875000000000000000000000
(.stop 127 t26521 t30748)
(.stop 127 t26521 t30750)))
(.right false 721875000000000000000000000
(.right true 267187500000000000000000000
(.stop 95 t26522 t30749)
(.stop 127 t26522 t30748))
(.right true 267187500000000000000000000
(.stop 127 t26522 t30751)
(.stop 127 t26522 t30750)))))
(.left true 358671875000000000000000000
(.right true 267187500000000000000000000
(.stop 127 t26525 t31142)
(.right false 721875000000000000000000000
(.stop 95 t26525 t30748)
(.stop 95 t26525 t30750)))
(.right true 267187500000000000000000000
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t26526 t30749)
(.stop 127 t26527 t30749))
(.left true 450761718750000000000000000
(.stop 95 t26526 t30751)
(.stop 127 t26527 t30751)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 127 t26526 t30748)
(.stop 127 t26526 t30750))
(.right false 721875000000000000000000000
(.stop 127 t26527 t30748)
(.stop 127 t26527 t30750))))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.left true 745449218750000000000000000
(.right true 124687500000000000000000000
(.stop 95 t26538 t30714)
(.right false 515625000000000000000000000
(.stop 95 t26538 t30712)
(.stop 95 t26538 t30713)))
(.left false 812500000000000000000000000
(.stop 63 t26541 t30707)
(.stop 63 t26542 t30707)))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 95 t26538 t30705)
(.left false 812500000000000000000000000
(.stop 95 t26539 t30706)
(.stop 95 t26540 t30706)))
(.right false 515625000000000000000000000
(.stop 63 t26555 t30705)
(.stop 95 t26555 t30706))))
(.right true 213750000000000000000000000
(.left true 745449218750000000000000000
(.right true 124687500000000000000000000
(.stop 95 t26667 t30714)
(.right false 515625000000000000000000000
(.stop 95 t26667 t30712)
(.stop 95 t26667 t30713)))
(.left false 937500000000000000000000000
(.stop 95 t26545 t30707)
(.right true 124687500000000000000000000
(.stop 63 t26546 t30714)
(.stop 95 t26546 t30747))))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t26543 t30705)
(.stop 95 t26544 t30705))
(.left false 937500000000000000000000000
(.stop 95 t26543 t30706)
(.stop 95 t26544 t30706)))
(.right false 515625000000000000000000000
(.stop 95 t31173 t30705)
(.stop 95 t31173 t30706)))))
(.left false 875000000000000000000000000
(.right true 213750000000000000000000000
(.left true 745449218750000000000000000
(.right true 124687500000000000000000000
(.stop 95 t26538 t30720)
(.stop 127 t26538 t30719))
(.left false 812500000000000000000000000
(.stop 63 t26541 t30716)
(.stop 63 t26542 t30716)))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t26539 t30717)
(.stop 95 t26540 t30717))
(.left false 812500000000000000000000000
(.stop 95 t26539 t30718)
(.stop 95 t26540 t30718)))
(.left false 812500000000000000000000000
(.stop 95 t26541 t30715)
(.stop 95 t26542 t30715))))
(.right true 213750000000000000000000000
(.left true 745449218750000000000000000
(.right true 124687500000000000000000000
(.stop 95 t26667 t30720)
(.left false 937500000000000000000000000
(.stop 95 t26543 t30719)
(.stop 95 t26544 t30719)))
(.left false 937500000000000000000000000
(.stop 95 t26545 t30716)
(.right true 124687500000000000000000000
(.stop 63 t26546 t30720)
(.stop 95 t26546 t30719))))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t26543 t30717)
(.stop 95 t26544 t30717))
(.right true 267187500000000000000000000
(.stop 127 t26667 t30751)
(.stop 127 t26667 t30750)))
(.left false 937500000000000000000000000
(.stop 95 t26545 t30715)
(.right false 721875000000000000000000000
(.stop 95 t26546 t30717)
(.stop 95 t26546 t30718)))))))
(.left false 875000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 63 t26547 t30950)
(.stop 31 t26548 t30950))
(.left true 1187480468750000000000000000
(.right true 213750000000000000000000000
(.stop 63 t26547 t30716)
(.stop 63 t26547 t30715))
(.stop 47 t26548 t30954)))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.right true 213750000000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t26551 t30707)
(.stop 63 t26552 t30707))
(.stop 95 t26664 t31006))
(.stop 47 t26553 t30950))
(.left true 1187480468750000000000000000
(.right true 213750000000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t26551 t30716)
(.stop 63 t26552 t30716))
(.stop 95 t26664 t30715))
(.stop 63 t26553 t30954))))))))
(.left false 750000000000000000000000000
(.left true 2937187500000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t26559 t30931)
(.stop 31 t26560 t30931))
(.left false 625000000000000000000000000
(.stop 31 t26559 t30976)
(.right false 618750000000000000000000000
(.stop 31 t26560 t30950)
(.stop 31 t26560 t30954))))
(.left false 625000000000000000000000000
(.stop 31 t26561 t30980)
(.right false 412500000000000000000000000
(.stop 23 t26562 t30931)
(.stop 23 t26562 t30976))))
(.left true 3894921875000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t26563 t30980)
(.stop 23 t26564 t30980))
(.left false 625000000000000000000000000
(.stop 15 t26565 t30980)
(.stop 15 t26566 t30980))))
(.left true 2937187500000000000000000000
(.left false 875000000000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.stop 47 t26569 t30931)
(.right false 618750000000000000000000000
(.stop 31 t26569 t30950)
(.stop 47 t26569 t30954)))
(.right false 412500000000000000000000000
(.stop 23 t26570 t30931)
(.stop 23 t26570 t30976)))
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left true 1776855468750000000000000000
(.stop 31 t26571 t30931)
(.stop 23 t26572 t30931))
(.left true 1776855468750000000000000000
(.right false 618750000000000000000000000
(.stop 31 t26571 t30950)
(.stop 31 t26571 t30954))
(.stop 31 t26572 t30976)))
(.right false 412500000000000000000000000
(.stop 23 t26573 t30931)
(.left true 2513574218750000000000000000
(.stop 23 t26574 t30976)
(.stop 23 t26575 t30976)))))
(.left false 875000000000000000000000000
(.left true 3894921875000000000000000000
(.stop 31 t26576 t30980)
(.stop 23 t26669 t30980))
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 23 t26579 t30931)
(.stop 23 t26579 t30976))
(.left true 4429042968750000000000000000
(.stop 15 t26580 t30980)
(.stop 15 t26581 t30980))))))))

theorem tree01_ok : Route.test 92 359 60933210706583 tree01 x0 y1 = true := by
  decide +kernel

def tree00 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1463750000000000000000000000
(.right false 412500000000000000000000000
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t26370 t30762)
(.stop 95 t26371 t30762))
(.left false 125000000000000000000000000
(.right false 309375000000000000000000000
(.stop 63 t26370 t30763)
(.left true 358671875000000000000000000
(.stop 63 t26372 t30764)
(.stop 63 t26373 t30764)))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t26374 t30763)
(.stop 47 t26375 t30763))
(.left true 358671875000000000000000000
(.stop 63 t26374 t30764)
(.stop 63 t26375 t30764)))))
(.left true 948046875000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t31166 t30762)
(.left false 125000000000000000000000000
(.stop 47 t26378 t31069)
(.stop 47 t26380 t31069)))
(.left false 125000000000000000000000000
(.stop 31 t26381 t31070)
(.stop 31 t26383 t31070))))
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t26384 t30762)
(.stop 63 t26385 t30762))
(.left true 358671875000000000000000000
(.stop 95 t26390 t30762)
(.right false 103125000000000000000000000
(.stop 47 t26391 t30765)
(.stop 63 t26391 t30766))))
(.left false 375000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t26384 t30763)
(.stop 63 t26385 t30763))
(.left true 358671875000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t26427 t30764)
(.stop 95 t26428 t30764))
(.left true 450761718750000000000000000
(.stop 63 t26386 t30764)
(.stop 63 t26387 t30764))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.stop 95 t26390 t30763)
(.left true 450761718750000000000000000
(.stop 63 t26392 t30763)
(.stop 63 t26393 t30763)))
(.left true 358671875000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t26432 t30764)
(.stop 95 t26433 t30764))
(.left true 450761718750000000000000000
(.stop 95 t26392 t30764)
(.stop 63 t26393 t30764))))))
(.left true 948046875000000000000000000
(.left false 375000000000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t26396 t30762)
(.left true 745449218750000000000000000
(.stop 47 t26397 t31069)
(.stop 47 t26398 t31069)))
(.right false 206250000000000000000000000
(.stop 63 t31167 t30762)
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.stop 47 t26399 t30763)
(.stop 63 t26399 t30764))
(.stop 47 t26400 t31069))))
(.left false 375000000000000000000000000
(.stop 47 t26401 t31070)
(.stop 127 t26461 t31070)))))
(.left false 250000000000000000000000000
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.stop 63 t26372 t30775)
(.left false 62500000000000000000000000
(.stop 95 t26411 t30778)
(.stop 95 t26412 t30778)))
(.right false 515625000000000000000000000
(.stop 63 t26373 t30775)
(.left true 450761718750000000000000000
(.stop 63 t26404 t30778)
(.stop 47 t26405 t30778))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t26407 t30775)
(.stop 95 t26408 t30775))
(.left false 187500000000000000000000000
(.right false 567187500000000000000000000
(.stop 95 t26407 t30785)
(.stop 95 t26407 t30786))
(.right false 567187500000000000000000000
(.stop 95 t26408 t30785)
(.stop 95 t26408 t30786))))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t26376 t30775)
(.stop 47 t26377 t30775))
(.left true 450761718750000000000000000
(.left false 187500000000000000000000000
(.stop 63 t26415 t30778)
(.stop 95 t26416 t30778))
(.stop 63 t26377 t30778)))))
(.left false 125000000000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 62500000000000000000000000
(.right false 670312500000000000000000000
(.stop 95 t26411 t30795)
(.stop 95 t26411 t30796))
(.right false 670312500000000000000000000
(.stop 95 t26412 t30795)
(.left true 303417968750000000000000000
(.stop 95 t26584 t30796)
(.stop 95 t26585 t30796))))
(.left false 62500000000000000000000000
(.right false 773437500000000000000000000
(.left true 303417968750000000000000000
(.left false 31250000000000000000000000
(.stop 95 t26588 t31077)
(.stop 95 t26589 t31077))
(.stop 95 t26587 t31077))
(.left true 303417968750000000000000000
(.left false 31250000000000000000000000
(.right true 298750000000000000000000000
(.stop 63 t26588 t31144)
(.stop 127 t26588 t31145))
(.right true 298750000000000000000000000
(.stop 63 t26589 t31144)
(.right false 799218750000000000000000000
(.stop 95 t26589 t31146)
(.right true 315937500000000000000000000
(.stop 95 t26589 t31147)
(.stop 95 t26589 t31149)))))
(.left false 31250000000000000000000000
(.stop 95 t26590 t31078)
(.left true 326440429687500000000000000
(.stop 95 t26591 t31078)
(.stop 95 t26592 t31078)))))
(.right false 773437500000000000000000000
(.left true 303417968750000000000000000
(.left false 93750000000000000000000000
(.stop 127 t26593 t31077)
(.right true 298750000000000000000000000
(.stop 63 t26594 t31151)
(.stop 127 t26594 t31152)))
(.left false 93750000000000000000000000
(.stop 95 t26595 t31077)
(.left true 326440429687500000000000000
(.stop 95 t26603 t31077)
(.stop 95 t26604 t31077))))
(.left true 303417968750000000000000000
(.left false 93750000000000000000000000
(.right true 298750000000000000000000000
(.stop 63 t26593 t31144)
(.right false 799218750000000000000000000
(.stop 127 t26593 t31146)
(.right true 315937500000000000000000000
(.stop 95 t26593 t31147)
(.left false 78125000000000000000000000
(.stop 127 t26597 t31149)
(.stop 127 t26598 t31149)))))
(.right true 298750000000000000000000000
(.stop 63 t26594 t31144)
(.right false 799218750000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t26594 t31158)
(.stop 127 t26594 t31159))
(.right true 315937500000000000000000000
(.stop 95 t26594 t31147)
(.left false 109375000000000000000000000
(.right true 327109375000000000000000000
(.stop 95 t26599 t31153)
(.stop 127 t26599 t31154))
(.right true 327109375000000000000000000
(.stop 95 t26600 t31153)
(.stop 127 t26600 t31154)))))))
(.left false 93750000000000000000000000
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 63 t26601 t31144)
(.right false 799218750000000000000000000
(.stop 95 t26601 t31146)
(.stop 95 t26601 t31156)))
(.stop 95 t26602 t31078))
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 63 t26603 t31144)
(.right false 799218750000000000000000000
(.stop 95 t26603 t31146)
(.stop 127 t26603 t31156)))
(.stop 95 t26604 t31078)))))))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.left false 62500000000000000000000000
(.stop 63 t26413 t30789)
(.stop 95 t26414 t30789))
(.stop 63 t26405 t30789))
(.left true 450761718750000000000000000
(.left false 62500000000000000000000000
(.right false 773437500000000000000000000
(.stop 95 t26413 t31077)
(.stop 95 t26413 t31078))
(.right false 773437500000000000000000000
(.stop 95 t26414 t31077)
(.left true 400112304687500000000000000
(.stop 95 t26605 t31078)
(.stop 63 t26606 t31078))))
(.stop 95 t26405 t30791))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.right false 670312500000000000000000000
(.left false 156250000000000000000000000
(.stop 95 t26607 t30795)
(.stop 95 t26608 t30795))
(.left false 156250000000000000000000000
(.left true 303417968750000000000000000
(.stop 95 t26609 t30796)
(.stop 95 t26610 t30796))
(.left true 303417968750000000000000000
(.stop 95 t26611 t30796)
(.stop 95 t26612 t30796))))
(.right false 670312500000000000000000000
(.left false 218750000000000000000000000
(.stop 95 t26613 t30795)
(.stop 127 t26614 t30795))
(.left false 218750000000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t26615 t30796)
(.stop 95 t26616 t30796))
(.left true 303417968750000000000000000
(.stop 127 t26617 t30796)
(.stop 127 t26618 t30796)))))
(.left false 187500000000000000000000000
(.right false 773437500000000000000000000
(.left false 156250000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 63 t26609 t31151)
(.stop 127 t26609 t31152))
(.left true 326440429687500000000000000
(.stop 95 t26619 t31077)
(.stop 95 t26620 t31077)))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t26611 t31151)
(.stop 127 t26611 t31152))
(.left true 326440429687500000000000000
(.stop 127 t26621 t31077)
(.stop 95 t26622 t31077))))
(.left false 156250000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 63 t26609 t31144)
(.right false 799218750000000000000000000
(.right true 315937500000000000000000000
(.stop 95 t26609 t31158)
(.stop 127 t26609 t31159))
(.right true 315937500000000000000000000
(.stop 95 t26609 t31147)
(.left false 140625000000000000000000000
(.right true 327109375000000000000000000
(.stop 95 t26623 t31153)
(.stop 127 t26623 t31154))
(.stop 159 t26624 t31149)))))
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 63 t26619 t31144)
(.right false 799218750000000000000000000
(.stop 95 t26619 t31146)
(.right true 315937500000000000000000000
(.stop 95 t26619 t31147)
(.stop 127 t26619 t31149))))
(.stop 127 t26620 t31078)))
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t26611 t31144)
(.right false 799218750000000000000000000
(.stop 159 t26611 t31146)
(.right true 315937500000000000000000000
(.stop 95 t26611 t31147)
(.left false 171875000000000000000000000
(.stop 127 t26625 t31149)
(.stop 127 t26626 t31149)))))
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 95 t26621 t31144)
(.right false 799218750000000000000000000
(.stop 127 t26621 t31146)
(.right true 315937500000000000000000000
(.stop 95 t26621 t31147)
(.stop 127 t26621 t31149))))
(.stop 127 t26622 t31078)))))
(.right false 773437500000000000000000000
(.left false 218750000000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t26615 t31077)
(.left true 326440429687500000000000000
(.stop 127 t26627 t31077)
(.stop 95 t26628 t31077)))
(.left true 303417968750000000000000000
(.stop 127 t26617 t31077)
(.stop 159 t26618 t31077)))
(.left false 218750000000000000000000000
(.left true 303417968750000000000000000
(.right true 298750000000000000000000000
(.stop 95 t26615 t31144)
(.right false 799218750000000000000000000
(.stop 127 t26615 t31146)
(.stop 159 t26615 t31156)))
(.left true 326440429687500000000000000
(.right true 298750000000000000000000000
(.stop 95 t26627 t31144)
(.right false 799218750000000000000000000
(.stop 127 t26627 t31146)
(.stop 127 t26627 t31156)))
(.stop 159 t26628 t31078)))
(.left true 303417968750000000000000000
(.stop 159 t26617 t31078)
(.left true 326440429687500000000000000
(.stop 159 t26629 t31078)
(.stop 127 t26630 t31078)))))))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t26415 t30789)
(.right false 670312500000000000000000000
(.stop 95 t26416 t30795)
(.stop 95 t26416 t30796)))
(.left false 187500000000000000000000000
(.right false 773437500000000000000000000
(.stop 127 t26415 t31077)
(.left true 400112304687500000000000000
(.stop 127 t26631 t31078)
(.stop 95 t26632 t31078)))
(.left true 400112304687500000000000000
(.right false 773437500000000000000000000
(.stop 95 t26635 t31077)
(.left false 218750000000000000000000000
(.stop 95 t26637 t31078)
(.stop 95 t26638 t31078)))
(.stop 95 t26636 t30791))))
(.right false 721875000000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t26409 t30789)
(.stop 63 t26410 t30789))
(.left false 187500000000000000000000000
(.stop 63 t26409 t30791)
(.stop 95 t26410 t30791)))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 125000000000000000000000000
(.stop 63 t26378 t31081)
(.left true 745449218750000000000000000
(.stop 63 t26420 t31081)
(.stop 47 t26421 t31081)))
(.left false 125000000000000000000000000
(.left true 745449218750000000000000000
(.stop 63 t26417 t31082)
(.stop 47 t26419 t31082))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 47 t26420 t30789)
(.stop 63 t26420 t30791))
(.stop 47 t26421 t31082))))
(.right false 618750000000000000000000000
(.stop 47 t31174 t31081)
(.left false 125000000000000000000000000
(.stop 47 t26381 t31082)
(.stop 47 t26383 t31082)))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.left false 312500000000000000000000000
(.stop 95 t26427 t30775)
(.stop 127 t26428 t30775))
(.left false 312500000000000000000000000
(.right false 567187500000000000000000000
(.stop 95 t26427 t30785)
(.stop 127 t26427 t30786))
(.right false 567187500000000000000000000
(.stop 95 t26428 t30785)
(.stop 127 t26428 t30786))))
(.right false 515625000000000000000000000
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.stop 63 t26388 t30775)
(.stop 63 t26431 t30775))
(.left true 450761718750000000000000000
(.stop 95 t26389 t30775)
(.stop 63 t26430 t30775)))
(.left false 312500000000000000000000000
(.left true 450761718750000000000000000
(.stop 95 t26388 t30778)
(.stop 63 t26431 t30778))
(.left true 450761718750000000000000000
(.stop 95 t26389 t30778)
(.stop 63 t26430 t30778)))))
(.left true 358671875000000000000000000
(.right false 515625000000000000000000000
(.left false 437500000000000000000000000
(.stop 127 t26432 t30775)
(.stop 127 t26433 t30775))
(.left false 437500000000000000000000000
(.stop 191 t26432 t30778)
(.stop 159 t26433 t30778)))
(.right false 515625000000000000000000000
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 95 t26434 t30775)
(.stop 95 t26435 t30775))
(.stop 95 t26393 t30775))
(.left true 450761718750000000000000000
(.left false 437500000000000000000000000
(.stop 127 t26434 t30778)
(.stop 127 t26435 t30778))
(.left false 437500000000000000000000000
(.stop 95 t26394 t30778)
(.stop 95 t26395 t30778))))))
(.left false 375000000000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 312500000000000000000000000
(.right false 670312500000000000000000000
(.left false 281250000000000000000000000
(.stop 127 t26641 t30795)
(.stop 127 t26642 t30795))
(.left false 281250000000000000000000000
(.stop 159 t26641 t30796)
(.stop 127 t26642 t30796)))
(.right false 670312500000000000000000000
(.stop 159 t26428 t30795)
(.stop 255 t26428 t30796)))
(.left false 312500000000000000000000000
(.right false 773437500000000000000000000
(.left false 281250000000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t26645 t31077)
(.stop 127 t26646 t31077))
(.stop 159 t26642 t31077))
(.left false 281250000000000000000000000
(.left true 303417968750000000000000000
(.stop 127 t26645 t31078)
(.stop 191 t26646 t31078))
(.stop 191 t26642 t31078)))
(.left true 303417968750000000000000000
(.right false 773437500000000000000000000
(.stop 127 t26643 t31077)
(.stop 159 t26643 t31078))
(.right false 773437500000000000000000000
(.stop 159 t26644 t31077)
(.stop 255 t26644 t31078)))))
(.left false 312500000000000000000000000
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.right false 670312500000000000000000000
(.stop 95 t26388 t30795)
(.stop 127 t26388 t30796))
(.stop 95 t26431 t30789))
(.left true 450761718750000000000000000
(.left true 400112304687500000000000000
(.right false 773437500000000000000000000
(.stop 127 t26438 t31077)
(.stop 191 t26438 t31078))
(.stop 127 t26439 t30791))
(.stop 95 t26431 t30791)))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.left true 400112304687500000000000000
(.stop 127 t26442 t30789)
(.stop 95 t26443 t30789))
(.stop 95 t26430 t30789))
(.left true 450761718750000000000000000
(.left true 400112304687500000000000000
(.right false 773437500000000000000000000
(.stop 127 t26442 t31077)
(.stop 127 t26442 t31078))
(.stop 127 t26443 t30791))
(.stop 127 t26430 t30791)))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.right false 670312500000000000000000000
(.stop 127 t26432 t30795)
(.stop 159 t26432 t30796))
(.stop 191 t26433 t30789))
(.left false 437500000000000000000000000
(.left true 303417968750000000000000000
(.stop 159 t26655 t30791)
(.stop 255 t26656 t30791))
(.stop 191 t26433 t30791)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.stop 191 t26434 t30789)
(.stop 127 t26435 t30789))
(.left false 437500000000000000000000000
(.left true 400112304687500000000000000
(.stop 127 t26657 t30791)
(.stop 127 t26658 t30791))
(.stop 159 t26435 t30791)))
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t26394 t30789)
(.stop 95 t26395 t30789))
(.left false 437500000000000000000000000
(.stop 127 t26394 t30791)
(.stop 127 t26395 t30791)))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 47 t26397 t30775)
(.stop 63 t26397 t30778))
(.stop 47 t26398 t31081))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 63 t26399 t30775)
(.stop 95 t26399 t30778))
(.stop 47 t26400 t31081)))
(.left false 375000000000000000000000000
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 63 t26397 t30789)
(.left false 312500000000000000000000000
(.stop 63 t26452 t30791)
(.stop 63 t26453 t30791)))
(.stop 47 t26398 t31082))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 437500000000000000000000000
(.stop 63 t26454 t30789)
(.stop 63 t26455 t30789))
(.left false 437500000000000000000000000
(.stop 63 t26454 t30791)
(.stop 95 t26455 t30791)))
(.stop 95 t26400 t31082))))
(.right false 618750000000000000000000000
(.left false 375000000000000000000000000
(.stop 47 t26401 t31081)
(.stop 47 t26461 t31081))
(.left false 375000000000000000000000000
(.stop 47 t26401 t31082)
(.stop 63 t26461 t31082)))))))
(.left true 2937187500000000000000000000
(.left false 250000000000000000000000000
(.right false 412500000000000000000000000
(.left true 2126796875000000000000000000
(.stop 31 t26462 t31070)
(.stop 23 t26463 t31070))
(.left true 2126796875000000000000000000
(.stop 47 t26462 t31085)
(.stop 23 t26463 t31085)))
(.right false 412500000000000000000000000
(.left true 2126796875000000000000000000
(.stop 31 t26465 t31070)
(.stop 23 t26468 t31070))
(.left true 2126796875000000000000000000
(.left false 375000000000000000000000000
(.stop 31 t26466 t31085)
(.stop 31 t26467 t31085))
(.stop 23 t26468 t31085))))
(.left false 250000000000000000000000000
(.left true 3894921875000000000000000000
(.stop 23 t26469 t31088)
(.stop 23 t26471 t31088))
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 23 t26472 t31070)
(.stop 15 t26472 t31085))
(.stop 23 t26473 t31088)))))
(.left true 1463750000000000000000000000
(.left false 750000000000000000000000000
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 625000000000000000000000000
(.left true 358671875000000000000000000
(.right false 103125000000000000000000000
(.stop 63 t26474 t30765)
(.stop 63 t26474 t30766))
(.right false 103125000000000000000000000
(.stop 63 t26475 t30765)
(.stop 95 t26475 t30766)))
(.right false 103125000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t26478 t30765)
(.stop 63 t26479 t30765))
(.left true 358671875000000000000000000
(.stop 63 t26478 t30766)
(.left true 450761718750000000000000000
(.stop 63 t26480 t30766)
(.stop 63 t26481 t30766)))))
(.left false 625000000000000000000000000
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.stop 127 t26474 t30763)
(.left true 450761718750000000000000000
(.stop 95 t26476 t30763)
(.stop 63 t26477 t30763)))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t26474 t30771)
(.stop 127 t26474 t30772))
(.left true 450761718750000000000000000
(.stop 127 t26476 t30764)
(.stop 95 t26477 t30764))))
(.right false 309375000000000000000000000
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t26478 t30769)
(.stop 95 t26478 t30770))
(.left true 450761718750000000000000000
(.stop 95 t26480 t30763)
(.stop 95 t26481 t30763)))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.stop 95 t26478 t30771)
(.stop 127 t26478 t30772))
(.left true 450761718750000000000000000
(.right false 360937500000000000000000000
(.stop 95 t26480 t30771)
(.stop 95 t26480 t30772))
(.stop 95 t26481 t30764))))))
(.left true 948046875000000000000000000
(.left false 625000000000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.stop 63 t26484 t30762)
(.stop 47 t26485 t30762))
(.left true 745449218750000000000000000
(.right false 309375000000000000000000000
(.stop 63 t26484 t30763)
(.stop 63 t26484 t30764))
(.stop 47 t26485 t31069)))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.stop 95 t26488 t30762)
(.stop 47 t26489 t30762))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.stop 63 t26488 t30763)
(.stop 47 t26489 t30763))
(.left true 745449218750000000000000000
(.stop 95 t26488 t30764)
(.stop 63 t26489 t30764)))))
(.left false 625000000000000000000000000
(.right false 206250000000000000000000000
(.stop 47 t26661 t30762)
(.stop 47 t26661 t31069))
(.right false 206250000000000000000000000
(.stop 63 t31175 t30762)
(.left true 1187480468750000000000000000
(.stop 47 t26494 t31069)
(.stop 31 t26495 t31069))))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t26496 t30775)
(.stop 159 t26497 t30775))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 95 t26498 t30775)
(.stop 95 t26499 t30775))
(.stop 95 t26477 t30775)))
(.left true 358671875000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t26496 t30778)
(.stop 191 t26497 t30778))
(.left true 450761718750000000000000000
(.left false 562500000000000000000000000
(.stop 127 t26498 t30778)
(.stop 127 t26499 t30778))
(.left false 562500000000000000000000000
(.stop 95 t26482 t30778)
(.stop 95 t26483 t30778)))))
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right false 464062500000000000000000000
(.stop 159 t26478 t30783)
(.stop 191 t26478 t30784))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.stop 127 t26500 t30775)
(.stop 127 t26501 t30775))
(.stop 127 t26481 t30775)))
(.left true 358671875000000000000000000
(.left false 687500000000000000000000000
(.stop 191 t26662 t30778)
(.stop 191 t26663 t30778))
(.left true 450761718750000000000000000
(.left false 687500000000000000000000000
(.stop 127 t26500 t30778)
(.stop 127 t26501 t30778))
(.stop 127 t26481 t30778)))))
(.left false 625000000000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.stop 159 t26496 t30789)
(.stop 159 t26497 t30789))
(.left false 562500000000000000000000000
(.stop 159 t26496 t30791)
(.stop 127 t26497 t30791)))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t26498 t30789)
(.stop 127 t26499 t30789))
(.left false 562500000000000000000000000
(.stop 127 t26498 t30791)
(.stop 127 t26499 t30791)))
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t26482 t30789)
(.stop 95 t26483 t30789))
(.left false 562500000000000000000000000
(.stop 127 t26482 t30791)
(.stop 95 t26483 t30791)))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 159 t26662 t30789)
(.stop 159 t26663 t30789))
(.stop 191 t26478 t30791))
(.left true 450761718750000000000000000
(.right false 721875000000000000000000000
(.stop 255 t26480 t30789)
(.stop 159 t26480 t30791))
(.right false 721875000000000000000000000
(.stop 159 t26481 t30789)
(.left false 687500000000000000000000000
(.stop 95 t26502 t30791)
(.stop 95 t26503 t30791)))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 95 t26484 t30775)
(.stop 95 t26484 t30778))
(.stop 95 t26485 t31081))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 95 t26488 t30775)
(.stop 127 t26488 t30778))
(.right false 515625000000000000000000000
(.stop 63 t26489 t30775)
(.stop 63 t26489 t30778))))
(.left false 625000000000000000000000000
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t26486 t30789)
(.stop 95 t26487 t30789))
(.left false 562500000000000000000000000
(.stop 95 t26486 t30791)
(.stop 95 t26487 t30791)))
(.left false 562500000000000000000000000
(.stop 63 t26506 t31082)
(.stop 63 t26507 t31082)))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t26490 t30789)
(.stop 95 t26491 t30789))
(.left false 687500000000000000000000000
(.stop 95 t26490 t30791)
(.stop 95 t26491 t30791)))
(.right false 721875000000000000000000000
(.stop 63 t26489 t30789)
(.stop 95 t26489 t30791)))))
(.left false 625000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t26492 t31081)
(.stop 31 t26493 t31081))
(.left true 1187480468750000000000000000
(.stop 47 t26492 t31082)
(.stop 31 t26493 t31082)))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t26494 t31081)
(.stop 31 t26495 t31081))
(.left true 1187480468750000000000000000
(.stop 47 t26494 t31082)
(.stop 31 t26495 t31082)))))))
(.right false 412500000000000000000000000
(.left true 579687500000000000000000000
(.right false 206250000000000000000000000
(.left false 875000000000000000000000000
(.right false 103125000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t26520 t30765)
(.stop 63 t31171 t30765))
(.left true 358671875000000000000000000
(.stop 95 t26520 t30766)
(.left true 450761718750000000000000000
(.stop 95 t26521 t30766)
(.stop 63 t26522 t30766))))
(.right false 103125000000000000000000000
(.left true 358671875000000000000000000
(.stop 63 t26525 t30765)
(.stop 95 t31172 t30765))
(.left true 358671875000000000000000000
(.stop 95 t26525 t30766)
(.left true 450761718750000000000000000
(.stop 95 t26526 t30766)
(.stop 95 t26527 t30766)))))
(.right false 309375000000000000000000000
(.left false 875000000000000000000000000
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t26520 t30769)
(.stop 95 t26520 t30770))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.stop 95 t26521 t30769)
(.stop 95 t26521 t30770))
(.stop 95 t26522 t30763)))
(.left true 358671875000000000000000000
(.right false 257812500000000000000000000
(.stop 95 t26525 t30769)
(.stop 95 t26525 t30770))
(.left true 450761718750000000000000000
(.right false 257812500000000000000000000
(.stop 95 t26526 t30769)
(.stop 95 t26526 t30770))
(.right false 257812500000000000000000000
(.stop 95 t26527 t30769)
(.stop 95 t26527 t30770)))))
(.left false 875000000000000000000000000
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.stop 127 t26520 t30771)
(.stop 127 t26520 t30772))
(.left true 450761718750000000000000000
(.right false 360937500000000000000000000
(.stop 95 t26521 t30771)
(.stop 127 t26521 t30772))
(.stop 127 t26522 t30764)))
(.left true 358671875000000000000000000
(.right false 360937500000000000000000000
(.stop 127 t26525 t30771)
(.stop 127 t26525 t30772))
(.left true 450761718750000000000000000
(.right false 360937500000000000000000000
(.stop 95 t26526 t30771)
(.stop 127 t26526 t30772))
(.left false 937500000000000000000000000
(.stop 95 t26530 t30764)
(.stop 95 t26531 t30764)))))))
(.left true 948046875000000000000000000
(.left false 875000000000000000000000000
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.stop 63 t26538 t30765)
(.stop 63 t26538 t30766))
(.stop 63 t26555 t30762))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.stop 95 t26538 t30763)
(.stop 63 t26555 t30763))
(.left true 745449218750000000000000000
(.stop 95 t26538 t30764)
(.stop 63 t26555 t30764))))
(.right false 206250000000000000000000000
(.left true 745449218750000000000000000
(.right false 103125000000000000000000000
(.stop 63 t26667 t30765)
(.stop 95 t26667 t30766))
(.left false 937500000000000000000000000
(.stop 63 t26545 t30762)
(.stop 63 t26546 t30762)))
(.right false 309375000000000000000000000
(.left true 745449218750000000000000000
(.left false 937500000000000000000000000
(.stop 63 t26543 t30763)
(.stop 63 t26544 t30763))
(.stop 95 t31173 t30763))
(.left true 745449218750000000000000000
(.stop 127 t26667 t30764)
(.stop 95 t31173 t30764)))))
(.left false 875000000000000000000000000
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.stop 47 t26547 t30762)
(.stop 31 t26548 t30762))
(.left true 1187480468750000000000000000
(.stop 47 t26547 t31069)
(.stop 31 t26548 t31069)))
(.right false 206250000000000000000000000
(.left true 1187480468750000000000000000
(.stop 63 t26664 t30762)
(.stop 47 t26553 t30762))
(.left true 1187480468750000000000000000
(.right false 309375000000000000000000000
(.stop 47 t26664 t30763)
(.stop 63 t26664 t30764))
(.stop 47 t26553 t31069))))))
(.left true 579687500000000000000000000
(.right false 618750000000000000000000000
(.left false 875000000000000000000000000
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right false 464062500000000000000000000
(.stop 159 t26520 t30783)
(.stop 191 t26520 t30784))
(.left true 450761718750000000000000000
(.right false 464062500000000000000000000
(.stop 127 t26521 t30783)
(.stop 127 t26521 t30784))
(.stop 127 t26522 t30775)))
(.left true 358671875000000000000000000
(.right false 567187500000000000000000000
(.stop 191 t26520 t30785)
(.stop 159 t26520 t30786))
(.left true 450761718750000000000000000
(.left false 812500000000000000000000000
(.stop 127 t26665 t30778)
(.stop 127 t26666 t30778))
(.stop 127 t26522 t30778))))
(.right false 515625000000000000000000000
(.left true 358671875000000000000000000
(.right false 464062500000000000000000000
(.stop 159 t26525 t30783)
(.stop 191 t26525 t30784))
(.left true 450761718750000000000000000
(.right false 464062500000000000000000000
(.stop 127 t26526 t30783)
(.stop 127 t26526 t30784))
(.left false 937500000000000000000000000
(.stop 95 t26530 t30775)
(.stop 95 t26531 t30775))))
(.left true 358671875000000000000000000
(.right false 567187500000000000000000000
(.stop 159 t26525 t30785)
(.stop 159 t26525 t30786))
(.left true 450761718750000000000000000
(.stop 255 t26526 t30778)
(.stop 159 t26527 t30778)))))
(.left false 875000000000000000000000000
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.stop 255 t26520 t30789)
(.stop 159 t26520 t30791))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.stop 159 t26521 t30789)
(.stop 127 t26522 t30789))
(.left true 450761718750000000000000000
(.stop 127 t26521 t30791)
(.stop 127 t26522 t30791))))
(.left true 358671875000000000000000000
(.right false 721875000000000000000000000
(.stop 191 t26525 t30789)
(.stop 127 t26525 t30791))
(.right false 721875000000000000000000000
(.left true 450761718750000000000000000
(.stop 159 t26526 t30789)
(.stop 127 t26527 t30789))
(.left true 450761718750000000000000000
(.stop 127 t26526 t30791)
(.stop 127 t26527 t30791))))))
(.left true 948046875000000000000000000
(.right false 618750000000000000000000000
(.left false 875000000000000000000000000
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 95 t26538 t30775)
(.stop 127 t26538 t30778))
(.right false 515625000000000000000000000
(.stop 95 t26555 t30775)
(.stop 95 t26555 t30778)))
(.left true 745449218750000000000000000
(.right false 515625000000000000000000000
(.stop 127 t26667 t30775)
(.stop 127 t26667 t30778))
(.right false 515625000000000000000000000
(.stop 95 t31173 t30775)
(.stop 95 t31173 t30778))))
(.left false 875000000000000000000000000
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 127 t26538 t30789)
(.stop 127 t26538 t30791))
(.right false 721875000000000000000000000
(.stop 95 t26555 t30789)
(.stop 95 t26555 t30791)))
(.left true 745449218750000000000000000
(.right false 721875000000000000000000000
(.stop 127 t26667 t30789)
(.stop 127 t26667 t30791))
(.right false 721875000000000000000000000
(.stop 95 t31173 t30789)
(.stop 95 t31173 t30791)))))
(.left false 875000000000000000000000000
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 63 t26547 t31081)
(.stop 31 t26548 t31081))
(.left true 1187480468750000000000000000
(.stop 63 t26547 t31082)
(.stop 47 t26548 t31082)))
(.right false 618750000000000000000000000
(.left true 1187480468750000000000000000
(.stop 95 t26664 t31081)
(.stop 47 t26553 t31081))
(.left true 1187480468750000000000000000
(.stop 95 t26664 t31082)
(.stop 47 t26553 t31082))))))))
(.left false 750000000000000000000000000
(.left true 2937187500000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t26559 t31070)
(.stop 31 t26560 t31070))
(.left false 625000000000000000000000000
(.stop 31 t26559 t31085)
(.stop 47 t26560 t31085)))
(.right false 412500000000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t26561 t31070)
(.stop 23 t26562 t31070))
(.left false 625000000000000000000000000
(.stop 23 t26561 t31085)
(.stop 23 t26562 t31085))))
(.left true 3894921875000000000000000000
(.left false 625000000000000000000000000
(.stop 23 t26563 t31088)
(.stop 23 t26564 t31088))
(.left false 625000000000000000000000000
(.stop 15 t26565 t31088)
(.stop 15 t26566 t31088))))
(.left true 2937187500000000000000000000
(.left false 875000000000000000000000000
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.stop 47 t26569 t31070)
(.right false 618750000000000000000000000
(.stop 31 t26569 t31081)
(.stop 31 t26569 t31082)))
(.right false 412500000000000000000000000
(.stop 23 t26570 t31070)
(.stop 23 t26570 t31085)))
(.left true 2126796875000000000000000000
(.right false 412500000000000000000000000
(.left true 1776855468750000000000000000
(.stop 31 t26571 t31070)
(.stop 23 t26572 t31070))
(.right false 618750000000000000000000000
(.stop 47 t26668 t31081)
(.stop 47 t26668 t31082)))
(.right false 412500000000000000000000000
(.stop 31 t26573 t31070)
(.stop 31 t26573 t31085))))
(.left false 875000000000000000000000000
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 15 t26576 t31070)
(.stop 15 t26576 t31085))
(.right false 412500000000000000000000000
(.stop 15 t26669 t31070)
(.stop 15 t26669 t31085)))
(.left true 3894921875000000000000000000
(.right false 412500000000000000000000000
(.stop 23 t26579 t31070)
(.stop 23 t26579 t31085))
(.left true 4429042968750000000000000000
(.stop 15 t26580 t31088)
(.stop 15 t26581 t31088))))))))

theorem tree00_ok : Route.test 92 359 60933210706583 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R060
