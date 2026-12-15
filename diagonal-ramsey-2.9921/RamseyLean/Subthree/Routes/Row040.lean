import Subthree.CheckedTree
import Subthree.Sides.Part220
import Subthree.Sides.Part221
import Subthree.Sides.Part222
import Subthree.Sides.Part223
import Subthree.Sides.Part224
import Subthree.Sides.Part225
import Subthree.Sides.Part226
import Subthree.Sides.Part228
import Subthree.Sides.Part229
import Subthree.Sides.Part230
import Subthree.Sides.Part231
import Subthree.Sides.Part232
import Subthree.Sides.Part233
import Subthree.Sides.Part234
import Subthree.Sides.Part235
import Subthree.Sides.Part269
import Subthree.Sides.Part270
import Subthree.Sides.Part271
import Subthree.Sides.Part272

/-! All 4220 leaves for one intermediate bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R040
open Curve Tables Kernel

set_option maxHeartbeats 1500000000
set_option maxRecDepth 100000

def row : PairRow := ⟨.b2,13,7,0,87043997,61251772749119⟩
theorem member : row ∈ pairs := by decide +kernel
def gx : Grid := ⟨260,92,0,0⟩
def gy : Grid := ⟨140,92,0,0⟩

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

def t17099 : Card gx false := ⟨Group220.side17099,Group220.side17099_sound⟩
def t20624 : Card gy true := ⟨Group269.side20624,Group269.side20624_sound⟩
def t20625 : Card gy true := ⟨Group269.side20625,Group269.side20625_sound⟩
def t17102 : Card gx false := ⟨Group220.side17102,Group220.side17102_sound⟩
def t17103 : Card gx false := ⟨Group220.side17103,Group220.side17103_sound⟩
def t17104 : Card gx false := ⟨Group220.side17104,Group220.side17104_sound⟩
def t20626 : Card gy true := ⟨Group269.side20626,Group269.side20626_sound⟩
def t20627 : Card gy true := ⟨Group269.side20627,Group269.side20627_sound⟩
def t20628 : Card gy true := ⟨Group269.side20628,Group269.side20628_sound⟩
def t17108 : Card gx false := ⟨Group220.side17108,Group220.side17108_sound⟩
def t20629 : Card gy true := ⟨Group269.side20629,Group269.side20629_sound⟩
def t17110 : Card gx false := ⟨Group220.side17110,Group220.side17110_sound⟩
def t20630 : Card gy true := ⟨Group269.side20630,Group269.side20630_sound⟩
def t20631 : Card gy true := ⟨Group269.side20631,Group269.side20631_sound⟩
def t20632 : Card gy true := ⟨Group269.side20632,Group269.side20632_sound⟩
def t20633 : Card gy true := ⟨Group269.side20633,Group269.side20633_sound⟩
def t17115 : Card gx false := ⟨Group220.side17115,Group220.side17115_sound⟩
def t17116 : Card gx false := ⟨Group220.side17116,Group220.side17116_sound⟩
def t17117 : Card gx false := ⟨Group220.side17117,Group220.side17117_sound⟩
def t20634 : Card gy true := ⟨Group269.side20634,Group269.side20634_sound⟩
def t20635 : Card gy true := ⟨Group269.side20635,Group269.side20635_sound⟩
def t17120 : Card gx false := ⟨Group220.side17120,Group220.side17120_sound⟩
def t17118 : Card gx false := ⟨Group220.side17118,Group220.side17118_sound⟩
def t20636 : Card gy true := ⟨Group269.side20636,Group269.side20636_sound⟩
def t20637 : Card gy true := ⟨Group269.side20637,Group269.side20637_sound⟩
def t17119 : Card gx false := ⟨Group220.side17119,Group220.side17119_sound⟩
def t17125 : Card gx false := ⟨Group221.side17125,Group221.side17125_sound⟩
def t17126 : Card gx false := ⟨Group221.side17126,Group221.side17126_sound⟩
def t17127 : Card gx false := ⟨Group221.side17127,Group221.side17127_sound⟩
def t17128 : Card gx false := ⟨Group221.side17128,Group221.side17128_sound⟩
def t20638 : Card gy true := ⟨Group269.side20638,Group269.side20638_sound⟩
def t20639 : Card gy true := ⟨Group269.side20639,Group269.side20639_sound⟩
def t20640 : Card gy true := ⟨Group269.side20640,Group269.side20640_sound⟩
def t20641 : Card gy true := ⟨Group269.side20641,Group269.side20641_sound⟩
def t20642 : Card gy true := ⟨Group269.side20642,Group269.side20642_sound⟩
def t20643 : Card gy true := ⟨Group269.side20643,Group269.side20643_sound⟩
def t20644 : Card gy true := ⟨Group269.side20644,Group269.side20644_sound⟩
def t20645 : Card gy true := ⟨Group269.side20645,Group269.side20645_sound⟩
def t20646 : Card gy true := ⟨Group269.side20646,Group269.side20646_sound⟩
def t20647 : Card gy true := ⟨Group269.side20647,Group269.side20647_sound⟩
def t20648 : Card gy true := ⟨Group269.side20648,Group269.side20648_sound⟩
def t20649 : Card gy true := ⟨Group269.side20649,Group269.side20649_sound⟩
def t17139 : Card gx false := ⟨Group221.side17139,Group221.side17139_sound⟩
def t20650 : Card gy true := ⟨Group269.side20650,Group269.side20650_sound⟩
def t20651 : Card gy true := ⟨Group269.side20651,Group269.side20651_sound⟩
def t17140 : Card gx false := ⟨Group221.side17140,Group221.side17140_sound⟩
def t20652 : Card gy true := ⟨Group269.side20652,Group269.side20652_sound⟩
def t20653 : Card gy true := ⟨Group269.side20653,Group269.side20653_sound⟩
def t20654 : Card gy true := ⟨Group269.side20654,Group269.side20654_sound⟩
def t17148 : Card gx false := ⟨Group221.side17148,Group221.side17148_sound⟩
def t17150 : Card gx false := ⟨Group221.side17150,Group221.side17150_sound⟩
def t20655 : Card gy true := ⟨Group269.side20655,Group269.side20655_sound⟩
def t17153 : Card gx false := ⟨Group221.side17153,Group221.side17153_sound⟩
def t17154 : Card gx false := ⟨Group221.side17154,Group221.side17154_sound⟩
def t20656 : Card gy true := ⟨Group269.side20656,Group269.side20656_sound⟩
def t20657 : Card gy true := ⟨Group269.side20657,Group269.side20657_sound⟩
def t20658 : Card gy true := ⟨Group269.side20658,Group269.side20658_sound⟩
def t17171 : Card gx false := ⟨Group221.side17171,Group221.side17171_sound⟩
def t17172 : Card gx false := ⟨Group221.side17172,Group221.side17172_sound⟩
def t20659 : Card gy true := ⟨Group269.side20659,Group269.side20659_sound⟩
def t20660 : Card gy true := ⟨Group269.side20660,Group269.side20660_sound⟩
def t20661 : Card gy true := ⟨Group269.side20661,Group269.side20661_sound⟩
def t20662 : Card gy true := ⟨Group269.side20662,Group269.side20662_sound⟩
def t17157 : Card gx false := ⟨Group221.side17157,Group221.side17157_sound⟩
def t17158 : Card gx false := ⟨Group221.side17158,Group221.side17158_sound⟩
def t20663 : Card gy true := ⟨Group270.side20663,Group270.side20663_sound⟩
def t17161 : Card gx false := ⟨Group221.side17161,Group221.side17161_sound⟩
def t20664 : Card gy true := ⟨Group270.side20664,Group270.side20664_sound⟩
def t17163 : Card gx false := ⟨Group221.side17163,Group221.side17163_sound⟩
def t20665 : Card gy true := ⟨Group270.side20665,Group270.side20665_sound⟩
def t20666 : Card gy true := ⟨Group270.side20666,Group270.side20666_sound⟩
def t20667 : Card gy true := ⟨Group270.side20667,Group270.side20667_sound⟩
def t17181 : Card gx false := ⟨Group222.side17181,Group222.side17181_sound⟩
def t17182 : Card gx false := ⟨Group222.side17182,Group222.side17182_sound⟩
def t17164 : Card gx false := ⟨Group221.side17164,Group221.side17164_sound⟩
def t17165 : Card gx false := ⟨Group221.side17165,Group221.side17165_sound⟩
def t20668 : Card gy true := ⟨Group270.side20668,Group270.side20668_sound⟩
def t20669 : Card gy true := ⟨Group270.side20669,Group270.side20669_sound⟩
def t17185 : Card gx false := ⟨Group222.side17185,Group222.side17185_sound⟩
def t17186 : Card gx false := ⟨Group222.side17186,Group222.side17186_sound⟩
def t20670 : Card gy true := ⟨Group270.side20670,Group270.side20670_sound⟩
def t20671 : Card gy true := ⟨Group270.side20671,Group270.side20671_sound⟩
def t20672 : Card gy true := ⟨Group270.side20672,Group270.side20672_sound⟩
def t17177 : Card gx false := ⟨Group221.side17177,Group221.side17177_sound⟩
def t20673 : Card gy true := ⟨Group270.side20673,Group270.side20673_sound⟩
def t17178 : Card gx false := ⟨Group221.side17178,Group221.side17178_sound⟩
def t17188 : Card gx false := ⟨Group222.side17188,Group222.side17188_sound⟩
def t20674 : Card gx false := ⟨Group270.side20674,Group270.side20674_sound⟩
def t20675 : Card gy true := ⟨Group270.side20675,Group270.side20675_sound⟩
def t20676 : Card gy true := ⟨Group270.side20676,Group270.side20676_sound⟩
def t20677 : Card gy true := ⟨Group270.side20677,Group270.side20677_sound⟩
def t20678 : Card gy true := ⟨Group270.side20678,Group270.side20678_sound⟩
def t20679 : Card gy true := ⟨Group270.side20679,Group270.side20679_sound⟩
def t20680 : Card gy true := ⟨Group270.side20680,Group270.side20680_sound⟩
def t20681 : Card gy true := ⟨Group270.side20681,Group270.side20681_sound⟩
def t20682 : Card gy true := ⟨Group270.side20682,Group270.side20682_sound⟩
def t17187 : Card gx false := ⟨Group222.side17187,Group222.side17187_sound⟩
def t20683 : Card gx false := ⟨Group270.side20683,Group270.side20683_sound⟩
def t17191 : Card gx false := ⟨Group222.side17191,Group222.side17191_sound⟩
def t17189 : Card gx false := ⟨Group222.side17189,Group222.side17189_sound⟩
def t17193 : Card gx false := ⟨Group222.side17193,Group222.side17193_sound⟩
def t20684 : Card gy true := ⟨Group270.side20684,Group270.side20684_sound⟩
def t20685 : Card gy true := ⟨Group270.side20685,Group270.side20685_sound⟩
def t17196 : Card gx false := ⟨Group222.side17196,Group222.side17196_sound⟩
def t17204 : Card gx false := ⟨Group222.side17204,Group222.side17204_sound⟩
def t17197 : Card gx false := ⟨Group222.side17197,Group222.side17197_sound⟩
def t20686 : Card gx false := ⟨Group270.side20686,Group270.side20686_sound⟩
def t17200 : Card gx false := ⟨Group222.side17200,Group222.side17200_sound⟩
def t17201 : Card gx false := ⟨Group222.side17201,Group222.side17201_sound⟩
def t17198 : Card gx false := ⟨Group222.side17198,Group222.side17198_sound⟩
def t20687 : Card gy true := ⟨Group270.side20687,Group270.side20687_sound⟩
def t20688 : Card gy true := ⟨Group270.side20688,Group270.side20688_sound⟩
def t17199 : Card gx false := ⟨Group222.side17199,Group222.side17199_sound⟩
def t17207 : Card gx false := ⟨Group222.side17207,Group222.side17207_sound⟩
def t17208 : Card gx false := ⟨Group222.side17208,Group222.side17208_sound⟩
def t17209 : Card gx false := ⟨Group222.side17209,Group222.side17209_sound⟩
def t17210 : Card gx false := ⟨Group222.side17210,Group222.side17210_sound⟩
def t17211 : Card gx false := ⟨Group222.side17211,Group222.side17211_sound⟩
def t17212 : Card gx false := ⟨Group222.side17212,Group222.side17212_sound⟩
def t17213 : Card gx false := ⟨Group222.side17213,Group222.side17213_sound⟩
def t17214 : Card gx false := ⟨Group222.side17214,Group222.side17214_sound⟩
def t17223 : Card gx false := ⟨Group222.side17223,Group222.side17223_sound⟩
def t17224 : Card gx false := ⟨Group222.side17224,Group222.side17224_sound⟩
def t17215 : Card gx false := ⟨Group222.side17215,Group222.side17215_sound⟩
def t17216 : Card gx false := ⟨Group222.side17216,Group222.side17216_sound⟩
def t17217 : Card gx false := ⟨Group222.side17217,Group222.side17217_sound⟩
def t17218 : Card gx false := ⟨Group222.side17218,Group222.side17218_sound⟩
def t20689 : Card gy true := ⟨Group270.side20689,Group270.side20689_sound⟩
def t20690 : Card gy true := ⟨Group270.side20690,Group270.side20690_sound⟩
def t17219 : Card gx false := ⟨Group222.side17219,Group222.side17219_sound⟩
def t17220 : Card gx false := ⟨Group222.side17220,Group222.side17220_sound⟩
def t17221 : Card gx false := ⟨Group222.side17221,Group222.side17221_sound⟩
def t17222 : Card gx false := ⟨Group222.side17222,Group222.side17222_sound⟩
def t17227 : Card gx false := ⟨Group222.side17227,Group222.side17227_sound⟩
def t20691 : Card gx false := ⟨Group270.side20691,Group270.side20691_sound⟩
def t17228 : Card gx false := ⟨Group222.side17228,Group222.side17228_sound⟩
def t17229 : Card gx false := ⟨Group222.side17229,Group222.side17229_sound⟩
def t17230 : Card gx false := ⟨Group222.side17230,Group222.side17230_sound⟩
def t17231 : Card gx false := ⟨Group222.side17231,Group222.side17231_sound⟩
def t17232 : Card gx false := ⟨Group222.side17232,Group222.side17232_sound⟩
def t17233 : Card gx false := ⟨Group222.side17233,Group222.side17233_sound⟩
def t17234 : Card gx false := ⟨Group222.side17234,Group222.side17234_sound⟩
def t17235 : Card gx false := ⟨Group222.side17235,Group222.side17235_sound⟩
def t17238 : Card gx false := ⟨Group222.side17238,Group222.side17238_sound⟩
def t17239 : Card gx false := ⟨Group222.side17239,Group222.side17239_sound⟩
def t17236 : Card gx false := ⟨Group222.side17236,Group222.side17236_sound⟩
def t17237 : Card gx false := ⟨Group222.side17237,Group222.side17237_sound⟩
def t17240 : Card gx false := ⟨Group222.side17240,Group222.side17240_sound⟩
def t20692 : Card gy true := ⟨Group270.side20692,Group270.side20692_sound⟩
def t17242 : Card gx false := ⟨Group222.side17242,Group222.side17242_sound⟩
def t17243 : Card gx false := ⟨Group222.side17243,Group222.side17243_sound⟩
def t17244 : Card gx false := ⟨Group222.side17244,Group222.side17244_sound⟩
def t17249 : Card gx false := ⟨Group222.side17249,Group222.side17249_sound⟩
def t20693 : Card gx false := ⟨Group270.side20693,Group270.side20693_sound⟩
def t17252 : Card gx false := ⟨Group222.side17252,Group222.side17252_sound⟩
def t20694 : Card gy true := ⟨Group270.side20694,Group270.side20694_sound⟩
def t17254 : Card gx false := ⟨Group222.side17254,Group222.side17254_sound⟩
def t17250 : Card gx false := ⟨Group222.side17250,Group222.side17250_sound⟩
def t17251 : Card gx false := ⟨Group222.side17251,Group222.side17251_sound⟩
def t17255 : Card gx false := ⟨Group222.side17255,Group222.side17255_sound⟩
def t17256 : Card gx false := ⟨Group222.side17256,Group222.side17256_sound⟩
def t17257 : Card gx false := ⟨Group222.side17257,Group222.side17257_sound⟩
def t17258 : Card gx false := ⟨Group222.side17258,Group222.side17258_sound⟩
def t17259 : Card gx false := ⟨Group223.side17259,Group223.side17259_sound⟩
def t17260 : Card gx false := ⟨Group223.side17260,Group223.side17260_sound⟩
def t17261 : Card gx false := ⟨Group223.side17261,Group223.side17261_sound⟩
def t20695 : Card gx false := ⟨Group270.side20695,Group270.side20695_sound⟩
def t17262 : Card gx false := ⟨Group223.side17262,Group223.side17262_sound⟩
def t17263 : Card gx false := ⟨Group223.side17263,Group223.side17263_sound⟩
def t17266 : Card gx false := ⟨Group223.side17266,Group223.side17266_sound⟩
def t17267 : Card gx false := ⟨Group223.side17267,Group223.side17267_sound⟩
def t17270 : Card gx false := ⟨Group223.side17270,Group223.side17270_sound⟩
def t17271 : Card gx false := ⟨Group223.side17271,Group223.side17271_sound⟩
def t17274 : Card gx false := ⟨Group223.side17274,Group223.side17274_sound⟩
def t17275 : Card gx false := ⟨Group223.side17275,Group223.side17275_sound⟩
def t17278 : Card gx false := ⟨Group223.side17278,Group223.side17278_sound⟩
def t17279 : Card gx false := ⟨Group223.side17279,Group223.side17279_sound⟩
def t17280 : Card gx false := ⟨Group223.side17280,Group223.side17280_sound⟩
def t17281 : Card gx false := ⟨Group223.side17281,Group223.side17281_sound⟩
def t20696 : Card gx false := ⟨Group270.side20696,Group270.side20696_sound⟩
def t17284 : Card gx false := ⟨Group223.side17284,Group223.side17284_sound⟩
def t17285 : Card gx false := ⟨Group223.side17285,Group223.side17285_sound⟩
def t20697 : Card gx false := ⟨Group270.side20697,Group270.side20697_sound⟩
def t17288 : Card gx false := ⟨Group223.side17288,Group223.side17288_sound⟩
def t17289 : Card gx false := ⟨Group223.side17289,Group223.side17289_sound⟩
def t17292 : Card gx false := ⟨Group223.side17292,Group223.side17292_sound⟩
def t17293 : Card gx false := ⟨Group223.side17293,Group223.side17293_sound⟩
def t17282 : Card gx false := ⟨Group223.side17282,Group223.side17282_sound⟩
def t17283 : Card gx false := ⟨Group223.side17283,Group223.side17283_sound⟩
def t17286 : Card gx false := ⟨Group223.side17286,Group223.side17286_sound⟩
def t17287 : Card gx false := ⟨Group223.side17287,Group223.side17287_sound⟩
def t17290 : Card gx false := ⟨Group223.side17290,Group223.side17290_sound⟩
def t17291 : Card gx false := ⟨Group223.side17291,Group223.side17291_sound⟩
def t17298 : Card gx false := ⟨Group223.side17298,Group223.side17298_sound⟩
def t17299 : Card gx false := ⟨Group223.side17299,Group223.side17299_sound⟩
def t17300 : Card gx false := ⟨Group223.side17300,Group223.side17300_sound⟩
def t17301 : Card gx false := ⟨Group223.side17301,Group223.side17301_sound⟩
def t17304 : Card gx false := ⟨Group223.side17304,Group223.side17304_sound⟩
def t17305 : Card gx false := ⟨Group223.side17305,Group223.side17305_sound⟩
def t17938 : Card gx false := ⟨Group232.side17938,Group232.side17938_sound⟩
def t17308 : Card gx false := ⟨Group223.side17308,Group223.side17308_sound⟩
def t17306 : Card gx false := ⟨Group223.side17306,Group223.side17306_sound⟩
def t17307 : Card gx false := ⟨Group223.side17307,Group223.side17307_sound⟩
def t17311 : Card gx false := ⟨Group223.side17311,Group223.side17311_sound⟩
def t17312 : Card gx false := ⟨Group223.side17312,Group223.side17312_sound⟩
def t17313 : Card gx false := ⟨Group223.side17313,Group223.side17313_sound⟩
def t17314 : Card gx false := ⟨Group223.side17314,Group223.side17314_sound⟩
def t20698 : Card gy true := ⟨Group270.side20698,Group270.side20698_sound⟩
def t17316 : Card gx false := ⟨Group223.side17316,Group223.side17316_sound⟩
def t17317 : Card gx false := ⟨Group223.side17317,Group223.side17317_sound⟩
def t20699 : Card gx false := ⟨Group270.side20699,Group270.side20699_sound⟩
def t17320 : Card gx false := ⟨Group223.side17320,Group223.side17320_sound⟩
def t17321 : Card gx false := ⟨Group223.side17321,Group223.side17321_sound⟩
def t17322 : Card gx false := ⟨Group223.side17322,Group223.side17322_sound⟩
def t17323 : Card gx false := ⟨Group223.side17323,Group223.side17323_sound⟩
def t17324 : Card gx false := ⟨Group223.side17324,Group223.side17324_sound⟩
def t17325 : Card gx false := ⟨Group223.side17325,Group223.side17325_sound⟩
def t17326 : Card gx false := ⟨Group223.side17326,Group223.side17326_sound⟩
def t20700 : Card gy true := ⟨Group270.side20700,Group270.side20700_sound⟩
def t20701 : Card gy true := ⟨Group270.side20701,Group270.side20701_sound⟩
def t17331 : Card gx false := ⟨Group223.side17331,Group223.side17331_sound⟩
def t17332 : Card gx false := ⟨Group223.side17332,Group223.side17332_sound⟩
def t17333 : Card gx false := ⟨Group223.side17333,Group223.side17333_sound⟩
def t20702 : Card gy true := ⟨Group270.side20702,Group270.side20702_sound⟩
def t20703 : Card gy true := ⟨Group270.side20703,Group270.side20703_sound⟩
def t17328 : Card gx false := ⟨Group223.side17328,Group223.side17328_sound⟩
def t17330 : Card gx false := ⟨Group223.side17330,Group223.side17330_sound⟩
def t20704 : Card gy true := ⟨Group270.side20704,Group270.side20704_sound⟩
def t20705 : Card gy true := ⟨Group270.side20705,Group270.side20705_sound⟩
def t17342 : Card gx false := ⟨Group223.side17342,Group223.side17342_sound⟩
def t17343 : Card gx false := ⟨Group223.side17343,Group223.side17343_sound⟩
def t17338 : Card gx false := ⟨Group223.side17338,Group223.side17338_sound⟩
def t17339 : Card gx false := ⟨Group223.side17339,Group223.side17339_sound⟩
def t17340 : Card gx false := ⟨Group223.side17340,Group223.side17340_sound⟩
def t17341 : Card gx false := ⟨Group223.side17341,Group223.side17341_sound⟩
def t20706 : Card gy true := ⟨Group270.side20706,Group270.side20706_sound⟩
def t20707 : Card gy true := ⟨Group270.side20707,Group270.side20707_sound⟩
def t17348 : Card gx false := ⟨Group224.side17348,Group224.side17348_sound⟩
def t17349 : Card gx false := ⟨Group224.side17349,Group224.side17349_sound⟩
def t17352 : Card gx false := ⟨Group224.side17352,Group224.side17352_sound⟩
def t20708 : Card gx false := ⟨Group270.side20708,Group270.side20708_sound⟩
def t17350 : Card gx false := ⟨Group224.side17350,Group224.side17350_sound⟩
def t17351 : Card gx false := ⟨Group224.side17351,Group224.side17351_sound⟩
def t17355 : Card gx false := ⟨Group224.side17355,Group224.side17355_sound⟩
def t17356 : Card gx false := ⟨Group224.side17356,Group224.side17356_sound⟩
def t17353 : Card gx false := ⟨Group224.side17353,Group224.side17353_sound⟩
def t17354 : Card gx false := ⟨Group224.side17354,Group224.side17354_sound⟩
def t20709 : Card gx false := ⟨Group270.side20709,Group270.side20709_sound⟩
def t20710 : Card gx false := ⟨Group270.side20710,Group270.side20710_sound⟩
def t17365 : Card gx false := ⟨Group224.side17365,Group224.side17365_sound⟩
def t17366 : Card gx false := ⟨Group224.side17366,Group224.side17366_sound⟩
def t17367 : Card gx false := ⟨Group224.side17367,Group224.side17367_sound⟩
def t17370 : Card gx false := ⟨Group224.side17370,Group224.side17370_sound⟩
def t17359 : Card gx false := ⟨Group224.side17359,Group224.side17359_sound⟩
def t17360 : Card gx false := ⟨Group224.side17360,Group224.side17360_sound⟩
def t17361 : Card gx false := ⟨Group224.side17361,Group224.side17361_sound⟩
def t17362 : Card gx false := ⟨Group224.side17362,Group224.side17362_sound⟩
def t17357 : Card gx false := ⟨Group224.side17357,Group224.side17357_sound⟩
def t17358 : Card gx false := ⟨Group224.side17358,Group224.side17358_sound⟩
def t20711 : Card gy true := ⟨Group270.side20711,Group270.side20711_sound⟩
def t20712 : Card gy true := ⟨Group270.side20712,Group270.side20712_sound⟩
def t20713 : Card gy true := ⟨Group270.side20713,Group270.side20713_sound⟩
def t20714 : Card gy true := ⟨Group270.side20714,Group270.side20714_sound⟩
def t20715 : Card gx false := ⟨Group270.side20715,Group270.side20715_sound⟩
def t17443 : Card gx false := ⟨Group225.side17443,Group225.side17443_sound⟩
def t17444 : Card gx false := ⟨Group225.side17444,Group225.side17444_sound⟩
def t17447 : Card gx false := ⟨Group225.side17447,Group225.side17447_sound⟩
def t17445 : Card gx false := ⟨Group225.side17445,Group225.side17445_sound⟩
def t17446 : Card gx false := ⟨Group225.side17446,Group225.side17446_sound⟩
def t20716 : Card gx false := ⟨Group270.side20716,Group270.side20716_sound⟩
def t20717 : Card gx false := ⟨Group270.side20717,Group270.side20717_sound⟩
def t17450 : Card gx false := ⟨Group225.side17450,Group225.side17450_sound⟩
def t17451 : Card gx false := ⟨Group225.side17451,Group225.side17451_sound⟩
def t17452 : Card gx false := ⟨Group225.side17452,Group225.side17452_sound⟩
def t17453 : Card gx false := ⟨Group225.side17453,Group225.side17453_sound⟩
def t17454 : Card gx false := ⟨Group225.side17454,Group225.side17454_sound⟩
def t17455 : Card gx false := ⟨Group225.side17455,Group225.side17455_sound⟩
def t18040 : Card gx false := ⟨Group234.side18040,Group234.side18040_sound⟩
def t17458 : Card gx false := ⟨Group225.side17458,Group225.side17458_sound⟩
def t17459 : Card gx false := ⟨Group225.side17459,Group225.side17459_sound⟩
def t17460 : Card gx false := ⟨Group225.side17460,Group225.side17460_sound⟩
def t17463 : Card gx false := ⟨Group225.side17463,Group225.side17463_sound⟩
def t20718 : Card gx false := ⟨Group270.side20718,Group270.side20718_sound⟩
def t17464 : Card gx false := ⟨Group225.side17464,Group225.side17464_sound⟩
def t17465 : Card gx false := ⟨Group225.side17465,Group225.side17465_sound⟩
def t17468 : Card gx false := ⟨Group225.side17468,Group225.side17468_sound⟩
def t17469 : Card gx false := ⟨Group225.side17469,Group225.side17469_sound⟩
def t17470 : Card gx false := ⟨Group225.side17470,Group225.side17470_sound⟩
def t20719 : Card gy true := ⟨Group270.side20719,Group270.side20719_sound⟩
def t20720 : Card gy true := ⟨Group270.side20720,Group270.side20720_sound⟩
def t20721 : Card gy true := ⟨Group270.side20721,Group270.side20721_sound⟩
def t20722 : Card gy true := ⟨Group270.side20722,Group270.side20722_sound⟩
def t17471 : Card gx false := ⟨Group225.side17471,Group225.side17471_sound⟩
def t17472 : Card gx false := ⟨Group226.side17472,Group226.side17472_sound⟩
def t20723 : Card gx false := ⟨Group270.side20723,Group270.side20723_sound⟩
def t20724 : Card gx false := ⟨Group270.side20724,Group270.side20724_sound⟩
def t17473 : Card gx false := ⟨Group226.side17473,Group226.side17473_sound⟩
def t17480 : Card gx false := ⟨Group226.side17480,Group226.side17480_sound⟩
def t17476 : Card gx false := ⟨Group226.side17476,Group226.side17476_sound⟩
def t17477 : Card gx false := ⟨Group226.side17477,Group226.side17477_sound⟩
def t18105 : Card gx false := ⟨Group235.side18105,Group235.side18105_sound⟩
def t18106 : Card gx false := ⟨Group235.side18106,Group235.side18106_sound⟩
def t18107 : Card gx false := ⟨Group235.side18107,Group235.side18107_sound⟩
def t18111 : Card gx false := ⟨Group235.side18111,Group235.side18111_sound⟩
def t20725 : Card gx false := ⟨Group270.side20725,Group270.side20725_sound⟩
def t20726 : Card gx false := ⟨Group270.side20726,Group270.side20726_sound⟩
def t17517 : Card gx false := ⟨Group226.side17517,Group226.side17517_sound⟩
def t17518 : Card gx false := ⟨Group226.side17518,Group226.side17518_sound⟩
def t17521 : Card gx false := ⟨Group226.side17521,Group226.side17521_sound⟩
def t17524 : Card gx false := ⟨Group226.side17524,Group226.side17524_sound⟩
def t18134 : Card gx false := ⟨Group235.side18134,Group235.side18134_sound⟩
def t18139 : Card gx false := ⟨Group235.side18139,Group235.side18139_sound⟩
def t18137 : Card gx false := ⟨Group235.side18137,Group235.side18137_sound⟩
def t18140 : Card gx false := ⟨Group235.side18140,Group235.side18140_sound⟩
def t20727 : Card gy true := ⟨Group270.side20727,Group270.side20727_sound⟩
def t20728 : Card gy true := ⟨Group270.side20728,Group270.side20728_sound⟩
def t20729 : Card gy true := ⟨Group270.side20729,Group270.side20729_sound⟩
def t20730 : Card gy true := ⟨Group270.side20730,Group270.side20730_sound⟩
def t17650 : Card gx false := ⟨Group228.side17650,Group228.side17650_sound⟩
def t17651 : Card gx false := ⟨Group228.side17651,Group228.side17651_sound⟩
def t18141 : Card gx false := ⟨Group235.side18141,Group235.side18141_sound⟩
def t17656 : Card gx false := ⟨Group228.side17656,Group228.side17656_sound⟩
def t20731 : Card gx false := ⟨Group270.side20731,Group270.side20731_sound⟩
def t17663 : Card gx false := ⟨Group228.side17663,Group228.side17663_sound⟩
def t17664 : Card gx false := ⟨Group228.side17664,Group228.side17664_sound⟩
def t18142 : Card gx false := ⟨Group235.side18142,Group235.side18142_sound⟩
def t17675 : Card gx false := ⟨Group228.side17675,Group228.side17675_sound⟩
def t18145 : Card gx false := ⟨Group235.side18145,Group235.side18145_sound⟩
def t17680 : Card gx false := ⟨Group228.side17680,Group228.side17680_sound⟩
def t17685 : Card gx false := ⟨Group228.side17685,Group228.side17685_sound⟩
def t20732 : Card gx false := ⟨Group270.side20732,Group270.side20732_sound⟩
def t17688 : Card gx false := ⟨Group228.side17688,Group228.side17688_sound⟩
def t17689 : Card gx false := ⟨Group228.side17689,Group228.side17689_sound⟩
def t20733 : Card gy true := ⟨Group270.side20733,Group270.side20733_sound⟩
def t20734 : Card gy true := ⟨Group270.side20734,Group270.side20734_sound⟩
def t20735 : Card gy true := ⟨Group270.side20735,Group270.side20735_sound⟩
def t20736 : Card gy true := ⟨Group270.side20736,Group270.side20736_sound⟩
def t18148 : Card gx false := ⟨Group235.side18148,Group235.side18148_sound⟩
def t17686 : Card gx false := ⟨Group228.side17686,Group228.side17686_sound⟩
def t17687 : Card gx false := ⟨Group228.side17687,Group228.side17687_sound⟩
def t17699 : Card gx false := ⟨Group229.side17699,Group229.side17699_sound⟩
def t17700 : Card gx false := ⟨Group229.side17700,Group229.side17700_sound⟩
def t17701 : Card gx false := ⟨Group229.side17701,Group229.side17701_sound⟩
def t17702 : Card gx false := ⟨Group229.side17702,Group229.side17702_sound⟩
def t17703 : Card gx false := ⟨Group229.side17703,Group229.side17703_sound⟩
def t17704 : Card gx false := ⟨Group229.side17704,Group229.side17704_sound⟩
def t17705 : Card gx false := ⟨Group229.side17705,Group229.side17705_sound⟩
def t17706 : Card gx false := ⟨Group229.side17706,Group229.side17706_sound⟩
def t17707 : Card gx false := ⟨Group229.side17707,Group229.side17707_sound⟩
def t17708 : Card gx false := ⟨Group229.side17708,Group229.side17708_sound⟩
def t17709 : Card gx false := ⟨Group229.side17709,Group229.side17709_sound⟩
def t17710 : Card gx false := ⟨Group229.side17710,Group229.side17710_sound⟩
def t17711 : Card gx false := ⟨Group229.side17711,Group229.side17711_sound⟩
def t17714 : Card gx false := ⟨Group229.side17714,Group229.side17714_sound⟩
def t17715 : Card gx false := ⟨Group229.side17715,Group229.side17715_sound⟩
def t17716 : Card gx false := ⟨Group229.side17716,Group229.side17716_sound⟩
def t20737 : Card gx false := ⟨Group270.side20737,Group270.side20737_sound⟩
def t17719 : Card gx false := ⟨Group229.side17719,Group229.side17719_sound⟩
def t17720 : Card gx false := ⟨Group229.side17720,Group229.side17720_sound⟩
def t17721 : Card gx false := ⟨Group229.side17721,Group229.side17721_sound⟩
def t17722 : Card gx false := ⟨Group229.side17722,Group229.side17722_sound⟩
def t17723 : Card gx false := ⟨Group229.side17723,Group229.side17723_sound⟩
def t17724 : Card gx false := ⟨Group229.side17724,Group229.side17724_sound⟩
def t17725 : Card gx false := ⟨Group229.side17725,Group229.side17725_sound⟩
def t17726 : Card gx false := ⟨Group229.side17726,Group229.side17726_sound⟩
def t20738 : Card gy true := ⟨Group270.side20738,Group270.side20738_sound⟩
def t17728 : Card gx false := ⟨Group229.side17728,Group229.side17728_sound⟩
def t17729 : Card gx false := ⟨Group229.side17729,Group229.side17729_sound⟩
def t20739 : Card gy true := ⟨Group270.side20739,Group270.side20739_sound⟩
def t17730 : Card gx false := ⟨Group229.side17730,Group229.side17730_sound⟩
def t17732 : Card gx false := ⟨Group229.side17732,Group229.side17732_sound⟩
def t17733 : Card gx false := ⟨Group229.side17733,Group229.side17733_sound⟩
def t20740 : Card gy true := ⟨Group270.side20740,Group270.side20740_sound⟩
def t17734 : Card gx false := ⟨Group229.side17734,Group229.side17734_sound⟩
def t17752 : Card gx false := ⟨Group229.side17752,Group229.side17752_sound⟩
def t17753 : Card gx false := ⟨Group229.side17753,Group229.side17753_sound⟩
def t17756 : Card gx false := ⟨Group229.side17756,Group229.side17756_sound⟩
def t17757 : Card gx false := ⟨Group229.side17757,Group229.side17757_sound⟩
def t17736 : Card gx false := ⟨Group229.side17736,Group229.side17736_sound⟩
def t17737 : Card gx false := ⟨Group229.side17737,Group229.side17737_sound⟩
def t17738 : Card gx false := ⟨Group229.side17738,Group229.side17738_sound⟩
def t17739 : Card gx false := ⟨Group229.side17739,Group229.side17739_sound⟩
def t17740 : Card gx false := ⟨Group229.side17740,Group229.side17740_sound⟩
def t17741 : Card gx false := ⟨Group229.side17741,Group229.side17741_sound⟩
def t20741 : Card gy true := ⟨Group270.side20741,Group270.side20741_sound⟩
def t20742 : Card gy true := ⟨Group271.side20742,Group271.side20742_sound⟩
def t17768 : Card gx false := ⟨Group229.side17768,Group229.side17768_sound⟩
def t17769 : Card gx false := ⟨Group229.side17769,Group229.side17769_sound⟩
def t17742 : Card gx false := ⟨Group229.side17742,Group229.side17742_sound⟩
def t17743 : Card gx false := ⟨Group229.side17743,Group229.side17743_sound⟩
def t17770 : Card gx false := ⟨Group229.side17770,Group229.side17770_sound⟩
def t17771 : Card gx false := ⟨Group229.side17771,Group229.side17771_sound⟩
def t17744 : Card gx false := ⟨Group229.side17744,Group229.side17744_sound⟩
def t20743 : Card gy true := ⟨Group271.side20743,Group271.side20743_sound⟩
def t17745 : Card gx false := ⟨Group229.side17745,Group229.side17745_sound⟩
def t17746 : Card gx false := ⟨Group229.side17746,Group229.side17746_sound⟩
def t17747 : Card gx false := ⟨Group229.side17747,Group229.side17747_sound⟩
def t17748 : Card gx false := ⟨Group229.side17748,Group229.side17748_sound⟩
def t17749 : Card gx false := ⟨Group229.side17749,Group229.side17749_sound⟩
def t20744 : Card gy true := ⟨Group271.side20744,Group271.side20744_sound⟩
def t17754 : Card gx false := ⟨Group229.side17754,Group229.side17754_sound⟩
def t17755 : Card gx false := ⟨Group229.side17755,Group229.side17755_sound⟩
def t17776 : Card gx false := ⟨Group229.side17776,Group229.side17776_sound⟩
def t17777 : Card gx false := ⟨Group229.side17777,Group229.side17777_sound⟩
def t17758 : Card gx false := ⟨Group229.side17758,Group229.side17758_sound⟩
def t17759 : Card gx false := ⟨Group229.side17759,Group229.side17759_sound⟩
def t17778 : Card gx false := ⟨Group229.side17778,Group229.side17778_sound⟩
def t17779 : Card gx false := ⟨Group229.side17779,Group229.side17779_sound⟩
def t17760 : Card gx false := ⟨Group229.side17760,Group229.side17760_sound⟩
def t17761 : Card gx false := ⟨Group229.side17761,Group229.side17761_sound⟩
def t17762 : Card gx false := ⟨Group229.side17762,Group229.side17762_sound⟩
def t17763 : Card gx false := ⟨Group229.side17763,Group229.side17763_sound⟩
def t17764 : Card gx false := ⟨Group229.side17764,Group229.side17764_sound⟩
def t17765 : Card gx false := ⟨Group229.side17765,Group229.side17765_sound⟩
def t17786 : Card gx false := ⟨Group229.side17786,Group229.side17786_sound⟩
def t17787 : Card gx false := ⟨Group229.side17787,Group229.side17787_sound⟩
def t17766 : Card gx false := ⟨Group229.side17766,Group229.side17766_sound⟩
def t17767 : Card gx false := ⟨Group229.side17767,Group229.side17767_sound⟩
def t17791 : Card gx false := ⟨Group229.side17791,Group229.side17791_sound⟩
def t17792 : Card gx false := ⟨Group229.side17792,Group229.side17792_sound⟩
def t20745 : Card gx false := ⟨Group271.side20745,Group271.side20745_sound⟩
def t20746 : Card gx false := ⟨Group271.side20746,Group271.side20746_sound⟩
def t17772 : Card gx false := ⟨Group229.side17772,Group229.side17772_sound⟩
def t17773 : Card gx false := ⟨Group229.side17773,Group229.side17773_sound⟩
def t20747 : Card gx false := ⟨Group271.side20747,Group271.side20747_sound⟩
def t20748 : Card gx false := ⟨Group271.side20748,Group271.side20748_sound⟩
def t17774 : Card gx false := ⟨Group229.side17774,Group229.side17774_sound⟩
def t17775 : Card gx false := ⟨Group229.side17775,Group229.side17775_sound⟩
def t20749 : Card gx false := ⟨Group271.side20749,Group271.side20749_sound⟩
def t20750 : Card gx false := ⟨Group271.side20750,Group271.side20750_sound⟩
def t20751 : Card gx false := ⟨Group271.side20751,Group271.side20751_sound⟩
def t20752 : Card gx false := ⟨Group271.side20752,Group271.side20752_sound⟩
def t20753 : Card gx false := ⟨Group271.side20753,Group271.side20753_sound⟩
def t20754 : Card gx false := ⟨Group271.side20754,Group271.side20754_sound⟩
def t20755 : Card gy true := ⟨Group271.side20755,Group271.side20755_sound⟩
def t20756 : Card gy true := ⟨Group271.side20756,Group271.side20756_sound⟩
def t20757 : Card gy true := ⟨Group271.side20757,Group271.side20757_sound⟩
def t20758 : Card gy true := ⟨Group271.side20758,Group271.side20758_sound⟩
def t20759 : Card gy true := ⟨Group271.side20759,Group271.side20759_sound⟩
def t20760 : Card gy true := ⟨Group271.side20760,Group271.side20760_sound⟩
def t20761 : Card gx false := ⟨Group271.side20761,Group271.side20761_sound⟩
def t20762 : Card gx false := ⟨Group271.side20762,Group271.side20762_sound⟩
def t17788 : Card gx false := ⟨Group229.side17788,Group229.side17788_sound⟩
def t20763 : Card gx false := ⟨Group271.side20763,Group271.side20763_sound⟩
def t17789 : Card gx false := ⟨Group229.side17789,Group229.side17789_sound⟩
def t17790 : Card gx false := ⟨Group229.side17790,Group229.side17790_sound⟩
def t17797 : Card gx false := ⟨Group230.side17797,Group230.side17797_sound⟩
def t17798 : Card gx false := ⟨Group230.side17798,Group230.side17798_sound⟩
def t20764 : Card gx false := ⟨Group271.side20764,Group271.side20764_sound⟩
def t20765 : Card gx false := ⟨Group271.side20765,Group271.side20765_sound⟩
def t17793 : Card gx false := ⟨Group230.side17793,Group230.side17793_sound⟩
def t17794 : Card gx false := ⟨Group230.side17794,Group230.side17794_sound⟩
def t17795 : Card gx false := ⟨Group230.side17795,Group230.side17795_sound⟩
def t17796 : Card gx false := ⟨Group230.side17796,Group230.side17796_sound⟩
def t17799 : Card gx false := ⟨Group230.side17799,Group230.side17799_sound⟩
def t20766 : Card gy true := ⟨Group271.side20766,Group271.side20766_sound⟩
def t20767 : Card gy true := ⟨Group271.side20767,Group271.side20767_sound⟩
def t20768 : Card gy true := ⟨Group271.side20768,Group271.side20768_sound⟩
def t17245 : Card gx false := ⟨Group222.side17245,Group222.side17245_sound⟩
def t17246 : Card gx false := ⟨Group222.side17246,Group222.side17246_sound⟩
def t17803 : Card gx false := ⟨Group230.side17803,Group230.side17803_sound⟩
def t17804 : Card gx false := ⟨Group230.side17804,Group230.side17804_sound⟩
def t17805 : Card gx false := ⟨Group230.side17805,Group230.side17805_sound⟩
def t17806 : Card gx false := ⟨Group230.side17806,Group230.side17806_sound⟩
def t20769 : Card gx false := ⟨Group271.side20769,Group271.side20769_sound⟩
def t20770 : Card gx false := ⟨Group271.side20770,Group271.side20770_sound⟩
def t20771 : Card gy true := ⟨Group271.side20771,Group271.side20771_sound⟩
def t17808 : Card gx false := ⟨Group230.side17808,Group230.side17808_sound⟩
def t17809 : Card gx false := ⟨Group230.side17809,Group230.side17809_sound⟩
def t17810 : Card gx false := ⟨Group230.side17810,Group230.side17810_sound⟩
def t17811 : Card gx false := ⟨Group230.side17811,Group230.side17811_sound⟩
def t17247 : Card gx false := ⟨Group222.side17247,Group222.side17247_sound⟩
def t17248 : Card gx false := ⟨Group222.side17248,Group222.side17248_sound⟩
def t17264 : Card gx false := ⟨Group223.side17264,Group223.side17264_sound⟩
def t17265 : Card gx false := ⟨Group223.side17265,Group223.side17265_sound⟩
def t17835 : Card gx false := ⟨Group230.side17835,Group230.side17835_sound⟩
def t17836 : Card gx false := ⟨Group230.side17836,Group230.side17836_sound⟩
def t17813 : Card gx false := ⟨Group230.side17813,Group230.side17813_sound⟩
def t17814 : Card gx false := ⟨Group230.side17814,Group230.side17814_sound⟩
def t17815 : Card gx false := ⟨Group230.side17815,Group230.side17815_sound⟩
def t17816 : Card gx false := ⟨Group230.side17816,Group230.side17816_sound⟩
def t17817 : Card gx false := ⟨Group230.side17817,Group230.side17817_sound⟩
def t17818 : Card gx false := ⟨Group230.side17818,Group230.side17818_sound⟩
def t17819 : Card gx false := ⟨Group230.side17819,Group230.side17819_sound⟩
def t17820 : Card gx false := ⟨Group230.side17820,Group230.side17820_sound⟩
def t17821 : Card gx false := ⟨Group230.side17821,Group230.side17821_sound⟩
def t17822 : Card gx false := ⟨Group230.side17822,Group230.side17822_sound⟩
def t20772 : Card gy true := ⟨Group271.side20772,Group271.side20772_sound⟩
def t20773 : Card gy true := ⟨Group271.side20773,Group271.side20773_sound⟩
def t17829 : Card gx false := ⟨Group230.side17829,Group230.side17829_sound⟩
def t17830 : Card gx false := ⟨Group230.side17830,Group230.side17830_sound⟩
def t17272 : Card gx false := ⟨Group223.side17272,Group223.side17272_sound⟩
def t17273 : Card gx false := ⟨Group223.side17273,Group223.side17273_sound⟩
def t17852 : Card gx false := ⟨Group230.side17852,Group230.side17852_sound⟩
def t17853 : Card gx false := ⟨Group230.side17853,Group230.side17853_sound⟩
def t17850 : Card gx false := ⟨Group230.side17850,Group230.side17850_sound⟩
def t17851 : Card gx false := ⟨Group230.side17851,Group230.side17851_sound⟩
def t17827 : Card gx false := ⟨Group230.side17827,Group230.side17827_sound⟩
def t17828 : Card gx false := ⟨Group230.side17828,Group230.side17828_sound⟩
def t17831 : Card gx false := ⟨Group230.side17831,Group230.side17831_sound⟩
def t17832 : Card gx false := ⟨Group230.side17832,Group230.side17832_sound⟩
def t17867 : Card gx false := ⟨Group231.side17867,Group231.side17867_sound⟩
def t17868 : Card gx false := ⟨Group231.side17868,Group231.side17868_sound⟩
def t17839 : Card gx false := ⟨Group230.side17839,Group230.side17839_sound⟩
def t17840 : Card gx false := ⟨Group230.side17840,Group230.side17840_sound⟩
def t17837 : Card gx false := ⟨Group230.side17837,Group230.side17837_sound⟩
def t17838 : Card gx false := ⟨Group230.side17838,Group230.side17838_sound⟩
def t17841 : Card gx false := ⟨Group230.side17841,Group230.side17841_sound⟩
def t17842 : Card gx false := ⟨Group230.side17842,Group230.side17842_sound⟩
def t17843 : Card gx false := ⟨Group230.side17843,Group230.side17843_sound⟩
def t17844 : Card gx false := ⟨Group230.side17844,Group230.side17844_sound⟩
def t20774 : Card gy true := ⟨Group271.side20774,Group271.side20774_sound⟩
def t17846 : Card gx false := ⟨Group230.side17846,Group230.side17846_sound⟩
def t17847 : Card gx false := ⟨Group230.side17847,Group230.side17847_sound⟩
def t17848 : Card gx false := ⟨Group230.side17848,Group230.side17848_sound⟩
def t17849 : Card gx false := ⟨Group230.side17849,Group230.side17849_sound⟩
def t17889 : Card gx false := ⟨Group231.side17889,Group231.side17889_sound⟩
def t17890 : Card gx false := ⟨Group231.side17890,Group231.side17890_sound⟩
def t17854 : Card gx false := ⟨Group230.side17854,Group230.side17854_sound⟩
def t17855 : Card gx false := ⟨Group230.side17855,Group230.side17855_sound⟩
def t20775 : Card gx false := ⟨Group271.side20775,Group271.side20775_sound⟩
def t20776 : Card gx false := ⟨Group271.side20776,Group271.side20776_sound⟩
def t17857 : Card gx false := ⟨Group230.side17857,Group230.side17857_sound⟩
def t17858 : Card gx false := ⟨Group231.side17858,Group231.side17858_sound⟩
def t17859 : Card gx false := ⟨Group231.side17859,Group231.side17859_sound⟩
def t17860 : Card gx false := ⟨Group231.side17860,Group231.side17860_sound⟩
def t17861 : Card gx false := ⟨Group231.side17861,Group231.side17861_sound⟩
def t17862 : Card gx false := ⟨Group231.side17862,Group231.side17862_sound⟩
def t20777 : Card gx false := ⟨Group271.side20777,Group271.side20777_sound⟩
def t20778 : Card gx false := ⟨Group271.side20778,Group271.side20778_sound⟩
def t17910 : Card gx false := ⟨Group231.side17910,Group231.side17910_sound⟩
def t17911 : Card gx false := ⟨Group232.side17911,Group232.side17911_sound⟩
def t17912 : Card gx false := ⟨Group232.side17912,Group232.side17912_sound⟩
def t17913 : Card gx false := ⟨Group232.side17913,Group232.side17913_sound⟩
def t17914 : Card gx false := ⟨Group232.side17914,Group232.side17914_sound⟩
def t17915 : Card gx false := ⟨Group232.side17915,Group232.side17915_sound⟩
def t17916 : Card gx false := ⟨Group232.side17916,Group232.side17916_sound⟩
def t17917 : Card gx false := ⟨Group232.side17917,Group232.side17917_sound⟩
def t17863 : Card gx false := ⟨Group231.side17863,Group231.side17863_sound⟩
def t17928 : Card gx false := ⟨Group232.side17928,Group232.side17928_sound⟩
def t17929 : Card gx false := ⟨Group232.side17929,Group232.side17929_sound⟩
def t17865 : Card gx false := ⟨Group231.side17865,Group231.side17865_sound⟩
def t17866 : Card gx false := ⟨Group231.side17866,Group231.side17866_sound⟩
def t17930 : Card gx false := ⟨Group232.side17930,Group232.side17930_sound⟩
def t17931 : Card gx false := ⟨Group232.side17931,Group232.side17931_sound⟩
def t17932 : Card gx false := ⟨Group232.side17932,Group232.side17932_sound⟩
def t17933 : Card gx false := ⟨Group232.side17933,Group232.side17933_sound⟩
def t17869 : Card gx false := ⟨Group231.side17869,Group231.side17869_sound⟩
def t17870 : Card gx false := ⟨Group231.side17870,Group231.side17870_sound⟩
def t17871 : Card gx false := ⟨Group231.side17871,Group231.side17871_sound⟩
def t17872 : Card gx false := ⟨Group231.side17872,Group231.side17872_sound⟩
def t20779 : Card gx false := ⟨Group271.side20779,Group271.side20779_sound⟩
def t20780 : Card gx false := ⟨Group271.side20780,Group271.side20780_sound⟩
def t20781 : Card gx false := ⟨Group271.side20781,Group271.side20781_sound⟩
def t20782 : Card gx false := ⟨Group271.side20782,Group271.side20782_sound⟩
def t17873 : Card gx false := ⟨Group231.side17873,Group231.side17873_sound⟩
def t17874 : Card gx false := ⟨Group231.side17874,Group231.side17874_sound⟩
def t20783 : Card gx false := ⟨Group271.side20783,Group271.side20783_sound⟩
def t20784 : Card gx false := ⟨Group271.side20784,Group271.side20784_sound⟩
def t17883 : Card gx false := ⟨Group231.side17883,Group231.side17883_sound⟩
def t17884 : Card gx false := ⟨Group231.side17884,Group231.side17884_sound⟩
def t17877 : Card gx false := ⟨Group231.side17877,Group231.side17877_sound⟩
def t17878 : Card gx false := ⟨Group231.side17878,Group231.side17878_sound⟩
def t17879 : Card gx false := ⟨Group231.side17879,Group231.side17879_sound⟩
def t17880 : Card gx false := ⟨Group231.side17880,Group231.side17880_sound⟩
def t17881 : Card gx false := ⟨Group231.side17881,Group231.side17881_sound⟩
def t17882 : Card gx false := ⟨Group231.side17882,Group231.side17882_sound⟩
def t20785 : Card gy true := ⟨Group271.side20785,Group271.side20785_sound⟩
def t20786 : Card gy true := ⟨Group271.side20786,Group271.side20786_sound⟩
def t20787 : Card gx false := ⟨Group271.side20787,Group271.side20787_sound⟩
def t20788 : Card gx false := ⟨Group271.side20788,Group271.side20788_sound⟩
def t20789 : Card gy true := ⟨Group271.side20789,Group271.side20789_sound⟩
def t20790 : Card gy true := ⟨Group271.side20790,Group271.side20790_sound⟩
def t20791 : Card gx false := ⟨Group271.side20791,Group271.side20791_sound⟩
def t20792 : Card gx false := ⟨Group271.side20792,Group271.side20792_sound⟩
def t20793 : Card gx false := ⟨Group271.side20793,Group271.side20793_sound⟩
def t20794 : Card gx false := ⟨Group271.side20794,Group271.side20794_sound⟩
def t20795 : Card gx false := ⟨Group271.side20795,Group271.side20795_sound⟩
def t20796 : Card gx false := ⟨Group271.side20796,Group271.side20796_sound⟩
def t20797 : Card gx false := ⟨Group271.side20797,Group271.side20797_sound⟩
def t20798 : Card gx false := ⟨Group271.side20798,Group271.side20798_sound⟩
def t20799 : Card gx false := ⟨Group271.side20799,Group271.side20799_sound⟩
def t20800 : Card gx false := ⟨Group271.side20800,Group271.side20800_sound⟩
def t17887 : Card gx false := ⟨Group231.side17887,Group231.side17887_sound⟩
def t17888 : Card gx false := ⟨Group231.side17888,Group231.side17888_sound⟩
def t20801 : Card gy true := ⟨Group271.side20801,Group271.side20801_sound⟩
def t20802 : Card gy true := ⟨Group271.side20802,Group271.side20802_sound⟩
def t17891 : Card gx false := ⟨Group231.side17891,Group231.side17891_sound⟩
def t17892 : Card gx false := ⟨Group231.side17892,Group231.side17892_sound⟩
def t17893 : Card gx false := ⟨Group231.side17893,Group231.side17893_sound⟩
def t17894 : Card gx false := ⟨Group231.side17894,Group231.side17894_sound⟩
def t20803 : Card gx false := ⟨Group271.side20803,Group271.side20803_sound⟩
def t20804 : Card gx false := ⟨Group271.side20804,Group271.side20804_sound⟩
def t20805 : Card gx false := ⟨Group271.side20805,Group271.side20805_sound⟩
def t20806 : Card gx false := ⟨Group271.side20806,Group271.side20806_sound⟩
def t20807 : Card gx false := ⟨Group271.side20807,Group271.side20807_sound⟩
def t20808 : Card gx false := ⟨Group271.side20808,Group271.side20808_sound⟩
def t17897 : Card gx false := ⟨Group231.side17897,Group231.side17897_sound⟩
def t17898 : Card gx false := ⟨Group231.side17898,Group231.side17898_sound⟩
def t20809 : Card gx false := ⟨Group271.side20809,Group271.side20809_sound⟩
def t20810 : Card gx false := ⟨Group271.side20810,Group271.side20810_sound⟩
def t20811 : Card gx false := ⟨Group271.side20811,Group271.side20811_sound⟩
def t20812 : Card gx false := ⟨Group271.side20812,Group271.side20812_sound⟩
def t20813 : Card gx false := ⟨Group271.side20813,Group271.side20813_sound⟩
def t20814 : Card gx false := ⟨Group271.side20814,Group271.side20814_sound⟩
def t20815 : Card gx false := ⟨Group271.side20815,Group271.side20815_sound⟩
def t20816 : Card gx false := ⟨Group271.side20816,Group271.side20816_sound⟩
def t17903 : Card gx false := ⟨Group231.side17903,Group231.side17903_sound⟩
def t20817 : Card gx false := ⟨Group272.side20817,Group272.side20817_sound⟩
def t20818 : Card gx false := ⟨Group272.side20818,Group272.side20818_sound⟩
def t20819 : Card gx false := ⟨Group272.side20819,Group272.side20819_sound⟩
def t17904 : Card gx false := ⟨Group231.side17904,Group231.side17904_sound⟩
def t17905 : Card gx false := ⟨Group231.side17905,Group231.side17905_sound⟩
def t20820 : Card gx false := ⟨Group272.side20820,Group272.side20820_sound⟩
def t20821 : Card gx false := ⟨Group272.side20821,Group272.side20821_sound⟩
def t20822 : Card gx false := ⟨Group272.side20822,Group272.side20822_sound⟩
def t20823 : Card gx false := ⟨Group272.side20823,Group272.side20823_sound⟩
def t17908 : Card gx false := ⟨Group231.side17908,Group231.side17908_sound⟩
def t17909 : Card gx false := ⟨Group231.side17909,Group231.side17909_sound⟩
def t17918 : Card gx false := ⟨Group232.side17918,Group232.side17918_sound⟩
def t20824 : Card gx false := ⟨Group272.side20824,Group272.side20824_sound⟩
def t17919 : Card gx false := ⟨Group232.side17919,Group232.side17919_sound⟩
def t17920 : Card gx false := ⟨Group232.side17920,Group232.side17920_sound⟩
def t20825 : Card gx false := ⟨Group272.side20825,Group272.side20825_sound⟩
def t17923 : Card gx false := ⟨Group232.side17923,Group232.side17923_sound⟩
def t17921 : Card gx false := ⟨Group232.side17921,Group232.side17921_sound⟩
def t17922 : Card gx false := ⟨Group232.side17922,Group232.side17922_sound⟩
def t20826 : Card gx false := ⟨Group272.side20826,Group272.side20826_sound⟩
def t20827 : Card gx false := ⟨Group272.side20827,Group272.side20827_sound⟩
def t17924 : Card gx false := ⟨Group232.side17924,Group232.side17924_sound⟩
def t17925 : Card gx false := ⟨Group232.side17925,Group232.side17925_sound⟩
def t17926 : Card gx false := ⟨Group232.side17926,Group232.side17926_sound⟩
def t17927 : Card gx false := ⟨Group232.side17927,Group232.side17927_sound⟩
def t17934 : Card gx false := ⟨Group232.side17934,Group232.side17934_sound⟩
def t17935 : Card gx false := ⟨Group232.side17935,Group232.side17935_sound⟩
def t17294 : Card gx false := ⟨Group223.side17294,Group223.side17294_sound⟩
def t17295 : Card gx false := ⟨Group223.side17295,Group223.side17295_sound⟩
def t17939 : Card gx false := ⟨Group232.side17939,Group232.side17939_sound⟩
def t17940 : Card gx false := ⟨Group232.side17940,Group232.side17940_sound⟩
def t17941 : Card gx false := ⟨Group232.side17941,Group232.side17941_sound⟩
def t17945 : Card gx false := ⟨Group232.side17945,Group232.side17945_sound⟩
def t17946 : Card gx false := ⟨Group232.side17946,Group232.side17946_sound⟩
def t17943 : Card gx false := ⟨Group232.side17943,Group232.side17943_sound⟩
def t17944 : Card gx false := ⟨Group232.side17944,Group232.side17944_sound⟩
def t17947 : Card gx false := ⟨Group232.side17947,Group232.side17947_sound⟩
def t17948 : Card gx false := ⟨Group232.side17948,Group232.side17948_sound⟩
def t17949 : Card gx false := ⟨Group232.side17949,Group232.side17949_sound⟩
def t17950 : Card gx false := ⟨Group232.side17950,Group232.side17950_sound⟩
def t17951 : Card gx false := ⟨Group232.side17951,Group232.side17951_sound⟩
def t17952 : Card gx false := ⟨Group232.side17952,Group232.side17952_sound⟩
def t17296 : Card gx false := ⟨Group223.side17296,Group223.side17296_sound⟩
def t17297 : Card gx false := ⟨Group223.side17297,Group223.side17297_sound⟩
def t20828 : Card gx false := ⟨Group272.side20828,Group272.side20828_sound⟩
def t20829 : Card gx false := ⟨Group272.side20829,Group272.side20829_sound⟩
def t17967 : Card gx false := ⟨Group232.side17967,Group232.side17967_sound⟩
def t17959 : Card gx false := ⟨Group232.side17959,Group232.side17959_sound⟩
def t17953 : Card gx false := ⟨Group232.side17953,Group232.side17953_sound⟩
def t17954 : Card gx false := ⟨Group232.side17954,Group232.side17954_sound⟩
def t17955 : Card gx false := ⟨Group232.side17955,Group232.side17955_sound⟩
def t17956 : Card gx false := ⟨Group232.side17956,Group232.side17956_sound⟩
def t17962 : Card gx false := ⟨Group232.side17962,Group232.side17962_sound⟩
def t17963 : Card gx false := ⟨Group232.side17963,Group232.side17963_sound⟩
def t17964 : Card gx false := ⟨Group232.side17964,Group232.side17964_sound⟩
def t17965 : Card gx false := ⟨Group232.side17965,Group232.side17965_sound⟩
def t17966 : Card gx false := ⟨Group232.side17966,Group232.side17966_sound⟩
def t17957 : Card gx false := ⟨Group232.side17957,Group232.side17957_sound⟩
def t17958 : Card gx false := ⟨Group232.side17958,Group232.side17958_sound⟩
def t17968 : Card gx false := ⟨Group232.side17968,Group232.side17968_sound⟩
def t17969 : Card gx false := ⟨Group232.side17969,Group232.side17969_sound⟩
def t17970 : Card gx false := ⟨Group232.side17970,Group232.side17970_sound⟩
def t17971 : Card gx false := ⟨Group232.side17971,Group232.side17971_sound⟩
def t17972 : Card gx false := ⟨Group232.side17972,Group232.side17972_sound⟩
def t17973 : Card gx false := ⟨Group233.side17973,Group233.side17973_sound⟩
def t20830 : Card gy true := ⟨Group272.side20830,Group272.side20830_sound⟩
def t20831 : Card gy true := ⟨Group272.side20831,Group272.side20831_sound⟩
def t17318 : Card gx false := ⟨Group223.side17318,Group223.side17318_sound⟩
def t17319 : Card gx false := ⟨Group223.side17319,Group223.side17319_sound⟩
def t20832 : Card gy true := ⟨Group272.side20832,Group272.side20832_sound⟩
def t20833 : Card gy true := ⟨Group272.side20833,Group272.side20833_sound⟩
def t20834 : Card gy true := ⟨Group272.side20834,Group272.side20834_sound⟩
def t20835 : Card gy true := ⟨Group272.side20835,Group272.side20835_sound⟩
def t20836 : Card gy true := ⟨Group272.side20836,Group272.side20836_sound⟩
def t20837 : Card gy true := ⟨Group272.side20837,Group272.side20837_sound⟩
def t17979 : Card gx false := ⟨Group233.side17979,Group233.side17979_sound⟩
def t17980 : Card gx false := ⟨Group233.side17980,Group233.side17980_sound⟩
def t17981 : Card gx false := ⟨Group233.side17981,Group233.side17981_sound⟩
def t17983 : Card gx false := ⟨Group233.side17983,Group233.side17983_sound⟩
def t17334 : Card gx false := ⟨Group223.side17334,Group223.side17334_sound⟩
def t17985 : Card gx false := ⟨Group233.side17985,Group233.side17985_sound⟩
def t17344 : Card gx false := ⟨Group223.side17344,Group223.side17344_sound⟩
def t17335 : Card gx false := ⟨Group223.side17335,Group223.side17335_sound⟩
def t17986 : Card gx false := ⟨Group233.side17986,Group233.side17986_sound⟩
def t17345 : Card gx false := ⟨Group223.side17345,Group223.side17345_sound⟩
def t17997 : Card gx false := ⟨Group233.side17997,Group233.side17997_sound⟩
def t17998 : Card gx false := ⟨Group233.side17998,Group233.side17998_sound⟩
def t17989 : Card gx false := ⟨Group233.side17989,Group233.side17989_sound⟩
def t17990 : Card gx false := ⟨Group233.side17990,Group233.side17990_sound⟩
def t17991 : Card gx false := ⟨Group233.side17991,Group233.side17991_sound⟩
def t17992 : Card gx false := ⟨Group233.side17992,Group233.side17992_sound⟩
def t17995 : Card gx false := ⟨Group233.side17995,Group233.side17995_sound⟩
def t17996 : Card gx false := ⟨Group233.side17996,Group233.side17996_sound⟩
def t17993 : Card gx false := ⟨Group233.side17993,Group233.side17993_sound⟩
def t17994 : Card gx false := ⟨Group233.side17994,Group233.side17994_sound⟩
def t20838 : Card gy true := ⟨Group272.side20838,Group272.side20838_sound⟩
def t20839 : Card gy true := ⟨Group272.side20839,Group272.side20839_sound⟩
def t20840 : Card gx false := ⟨Group272.side20840,Group272.side20840_sound⟩
def t20841 : Card gx false := ⟨Group272.side20841,Group272.side20841_sound⟩
def t18015 : Card gx false := ⟨Group233.side18015,Group233.side18015_sound⟩
def t18016 : Card gx false := ⟨Group233.side18016,Group233.side18016_sound⟩
def t20842 : Card gx false := ⟨Group272.side20842,Group272.side20842_sound⟩
def t18024 : Card gx false := ⟨Group233.side18024,Group233.side18024_sound⟩
def t20843 : Card gy true := ⟨Group272.side20843,Group272.side20843_sound⟩
def t20844 : Card gy true := ⟨Group272.side20844,Group272.side20844_sound⟩
def t20845 : Card gy true := ⟨Group272.side20845,Group272.side20845_sound⟩
def t20846 : Card gy true := ⟨Group272.side20846,Group272.side20846_sound⟩
def t20847 : Card gx false := ⟨Group272.side20847,Group272.side20847_sound⟩
def t20848 : Card gx false := ⟨Group272.side20848,Group272.side20848_sound⟩
def t18021 : Card gx false := ⟨Group233.side18021,Group233.side18021_sound⟩
def t18022 : Card gx false := ⟨Group233.side18022,Group233.side18022_sound⟩
def t20849 : Card gx false := ⟨Group272.side20849,Group272.side20849_sound⟩
def t20850 : Card gx false := ⟨Group272.side20850,Group272.side20850_sound⟩
def t18007 : Card gx false := ⟨Group233.side18007,Group233.side18007_sound⟩
def t18008 : Card gx false := ⟨Group233.side18008,Group233.side18008_sound⟩
def t20851 : Card gy true := ⟨Group272.side20851,Group272.side20851_sound⟩
def t20852 : Card gy true := ⟨Group272.side20852,Group272.side20852_sound⟩
def t20853 : Card gx false := ⟨Group272.side20853,Group272.side20853_sound⟩
def t20854 : Card gx false := ⟨Group272.side20854,Group272.side20854_sound⟩
def t18001 : Card gx false := ⟨Group233.side18001,Group233.side18001_sound⟩
def t18002 : Card gx false := ⟨Group233.side18002,Group233.side18002_sound⟩
def t18011 : Card gx false := ⟨Group233.side18011,Group233.side18011_sound⟩
def t18012 : Card gx false := ⟨Group233.side18012,Group233.side18012_sound⟩
def t18005 : Card gx false := ⟨Group233.side18005,Group233.side18005_sound⟩
def t18006 : Card gx false := ⟨Group233.side18006,Group233.side18006_sound⟩
def t20855 : Card gx false := ⟨Group272.side20855,Group272.side20855_sound⟩
def t20856 : Card gx false := ⟨Group272.side20856,Group272.side20856_sound⟩
def t20857 : Card gx false := ⟨Group272.side20857,Group272.side20857_sound⟩
def t20858 : Card gx false := ⟨Group272.side20858,Group272.side20858_sound⟩
def t20859 : Card gy true := ⟨Group272.side20859,Group272.side20859_sound⟩
def t20860 : Card gy true := ⟨Group272.side20860,Group272.side20860_sound⟩
def t20861 : Card gy true := ⟨Group272.side20861,Group272.side20861_sound⟩
def t20862 : Card gy true := ⟨Group272.side20862,Group272.side20862_sound⟩
def t18017 : Card gx false := ⟨Group233.side18017,Group233.side18017_sound⟩
def t18018 : Card gx false := ⟨Group233.side18018,Group233.side18018_sound⟩
def t18019 : Card gx false := ⟨Group233.side18019,Group233.side18019_sound⟩
def t18020 : Card gx false := ⟨Group233.side18020,Group233.side18020_sound⟩
def t18033 : Card gx false := ⟨Group233.side18033,Group233.side18033_sound⟩
def t18034 : Card gx false := ⟨Group234.side18034,Group234.side18034_sound⟩
def t18023 : Card gx false := ⟨Group233.side18023,Group233.side18023_sound⟩
def t18027 : Card gx false := ⟨Group233.side18027,Group233.side18027_sound⟩
def t18028 : Card gx false := ⟨Group233.side18028,Group233.side18028_sound⟩
def t18029 : Card gx false := ⟨Group233.side18029,Group233.side18029_sound⟩
def t18030 : Card gx false := ⟨Group233.side18030,Group233.side18030_sound⟩
def t18025 : Card gx false := ⟨Group233.side18025,Group233.side18025_sound⟩
def t18026 : Card gx false := ⟨Group233.side18026,Group233.side18026_sound⟩
def t18031 : Card gx false := ⟨Group233.side18031,Group233.side18031_sound⟩
def t18032 : Card gx false := ⟨Group233.side18032,Group233.side18032_sound⟩
def t18035 : Card gx false := ⟨Group234.side18035,Group234.side18035_sound⟩
def t20863 : Card gx false := ⟨Group272.side20863,Group272.side20863_sound⟩
def t20864 : Card gx false := ⟨Group272.side20864,Group272.side20864_sound⟩
def t18041 : Card gx false := ⟨Group234.side18041,Group234.side18041_sound⟩
def t18042 : Card gx false := ⟨Group234.side18042,Group234.side18042_sound⟩
def t17399 : Card gx false := ⟨Group224.side17399,Group224.side17399_sound⟩
def t17400 : Card gx false := ⟨Group224.side17400,Group224.side17400_sound⟩
def t18043 : Card gx false := ⟨Group234.side18043,Group234.side18043_sound⟩
def t18044 : Card gx false := ⟨Group234.side18044,Group234.side18044_sound⟩
def t18045 : Card gx false := ⟨Group234.side18045,Group234.side18045_sound⟩
def t18046 : Card gx false := ⟨Group234.side18046,Group234.side18046_sound⟩
def t18047 : Card gx false := ⟨Group234.side18047,Group234.side18047_sound⟩
def t18048 : Card gx false := ⟨Group234.side18048,Group234.side18048_sound⟩
def t18049 : Card gx false := ⟨Group234.side18049,Group234.side18049_sound⟩
def t18050 : Card gx false := ⟨Group234.side18050,Group234.side18050_sound⟩
def t18053 : Card gx false := ⟨Group234.side18053,Group234.side18053_sound⟩
def t18054 : Card gx false := ⟨Group234.side18054,Group234.side18054_sound⟩
def t18051 : Card gx false := ⟨Group234.side18051,Group234.side18051_sound⟩
def t18052 : Card gx false := ⟨Group234.side18052,Group234.side18052_sound⟩
def t17393 : Card gx false := ⟨Group224.side17393,Group224.side17393_sound⟩
def t17394 : Card gx false := ⟨Group224.side17394,Group224.side17394_sound⟩
def t18057 : Card gx false := ⟨Group234.side18057,Group234.side18057_sound⟩
def t18058 : Card gx false := ⟨Group234.side18058,Group234.side18058_sound⟩
def t17377 : Card gx false := ⟨Group224.side17377,Group224.side17377_sound⟩
def t17378 : Card gx false := ⟨Group224.side17378,Group224.side17378_sound⟩
def t17380 : Card gx false := ⟨Group224.side17380,Group224.side17380_sound⟩
def t17382 : Card gx false := ⟨Group224.side17382,Group224.side17382_sound⟩
def t18061 : Card gx false := ⟨Group234.side18061,Group234.side18061_sound⟩
def t18062 : Card gx false := ⟨Group234.side18062,Group234.side18062_sound⟩
def t20865 : Card gy true := ⟨Group272.side20865,Group272.side20865_sound⟩
def t20866 : Card gy true := ⟨Group272.side20866,Group272.side20866_sound⟩
def t18065 : Card gx false := ⟨Group234.side18065,Group234.side18065_sound⟩
def t18066 : Card gx false := ⟨Group234.side18066,Group234.side18066_sound⟩
def t18067 : Card gx false := ⟨Group234.side18067,Group234.side18067_sound⟩
def t18068 : Card gx false := ⟨Group234.side18068,Group234.side18068_sound⟩
def t20867 : Card gy true := ⟨Group272.side20867,Group272.side20867_sound⟩
def t18069 : Card gx false := ⟨Group234.side18069,Group234.side18069_sound⟩
def t18070 : Card gx false := ⟨Group234.side18070,Group234.side18070_sound⟩
def t18071 : Card gx false := ⟨Group234.side18071,Group234.side18071_sound⟩
def t18072 : Card gx false := ⟨Group234.side18072,Group234.side18072_sound⟩
def t20868 : Card gy true := ⟨Group272.side20868,Group272.side20868_sound⟩
def t20869 : Card gy true := ⟨Group272.side20869,Group272.side20869_sound⟩
def t18073 : Card gx false := ⟨Group234.side18073,Group234.side18073_sound⟩
def t18074 : Card gx false := ⟨Group234.side18074,Group234.side18074_sound⟩
def t18077 : Card gx false := ⟨Group234.side18077,Group234.side18077_sound⟩
def t18078 : Card gx false := ⟨Group234.side18078,Group234.side18078_sound⟩
def t18079 : Card gx false := ⟨Group234.side18079,Group234.side18079_sound⟩
def t18080 : Card gx false := ⟨Group234.side18080,Group234.side18080_sound⟩
def t18081 : Card gx false := ⟨Group234.side18081,Group234.side18081_sound⟩
def t18082 : Card gx false := ⟨Group234.side18082,Group234.side18082_sound⟩
def t18085 : Card gx false := ⟨Group234.side18085,Group234.side18085_sound⟩
def t18086 : Card gx false := ⟨Group234.side18086,Group234.side18086_sound⟩
def t18095 : Card gx false := ⟨Group235.side18095,Group235.side18095_sound⟩
def t18096 : Card gx false := ⟨Group235.side18096,Group235.side18096_sound⟩
def t20870 : Card gx false := ⟨Group272.side20870,Group272.side20870_sound⟩
def t20871 : Card gx false := ⟨Group272.side20871,Group272.side20871_sound⟩
def t17466 : Card gx false := ⟨Group225.side17466,Group225.side17466_sound⟩
def t18087 : Card gx false := ⟨Group234.side18087,Group234.side18087_sound⟩
def t18088 : Card gx false := ⟨Group234.side18088,Group234.side18088_sound⟩
def t17467 : Card gx false := ⟨Group225.side17467,Group225.side17467_sound⟩
def t18089 : Card gx false := ⟨Group234.side18089,Group234.side18089_sound⟩
def t18090 : Card gx false := ⟨Group234.side18090,Group234.side18090_sound⟩
def t20872 : Card gx false := ⟨Group272.side20872,Group272.side20872_sound⟩
def t20873 : Card gx false := ⟨Group272.side20873,Group272.side20873_sound⟩
def t20874 : Card gy true := ⟨Group272.side20874,Group272.side20874_sound⟩
def t20875 : Card gy true := ⟨Group272.side20875,Group272.side20875_sound⟩
def t17462 : Card gx false := ⟨Group225.side17462,Group225.side17462_sound⟩
def t20876 : Card gx false := ⟨Group272.side20876,Group272.side20876_sound⟩
def t20877 : Card gx false := ⟨Group272.side20877,Group272.side20877_sound⟩
def t20878 : Card gx false := ⟨Group272.side20878,Group272.side20878_sound⟩
def t20879 : Card gx false := ⟨Group272.side20879,Group272.side20879_sound⟩
def t20880 : Card gx false := ⟨Group272.side20880,Group272.side20880_sound⟩
def t20881 : Card gx false := ⟨Group272.side20881,Group272.side20881_sound⟩
def t17461 : Card gx false := ⟨Group225.side17461,Group225.side17461_sound⟩
def t18093 : Card gx false := ⟨Group234.side18093,Group234.side18093_sound⟩
def t18094 : Card gx false := ⟨Group234.side18094,Group234.side18094_sound⟩
def t18097 : Card gx false := ⟨Group235.side18097,Group235.side18097_sound⟩
def t18098 : Card gx false := ⟨Group235.side18098,Group235.side18098_sound⟩
def t18103 : Card gx false := ⟨Group235.side18103,Group235.side18103_sound⟩
def t18104 : Card gx false := ⟨Group235.side18104,Group235.side18104_sound⟩
def t18112 : Card gx false := ⟨Group235.side18112,Group235.side18112_sound⟩
def t18113 : Card gx false := ⟨Group235.side18113,Group235.side18113_sound⟩
def t20882 : Card gy true := ⟨Group272.side20882,Group272.side20882_sound⟩
def t20883 : Card gy true := ⟨Group272.side20883,Group272.side20883_sound⟩
def t20884 : Card gy true := ⟨Group272.side20884,Group272.side20884_sound⟩
def t18119 : Card gx false := ⟨Group235.side18119,Group235.side18119_sound⟩
def t18120 : Card gx false := ⟨Group235.side18120,Group235.side18120_sound⟩
def t18121 : Card gx false := ⟨Group235.side18121,Group235.side18121_sound⟩
def t18122 : Card gx false := ⟨Group235.side18122,Group235.side18122_sound⟩
def t20885 : Card gx false := ⟨Group272.side20885,Group272.side20885_sound⟩
def t18154 : Card gx false := ⟨Group235.side18154,Group235.side18154_sound⟩
def t17717 : Card gx false := ⟨Group229.side17717,Group229.side17717_sound⟩
def t17718 : Card gx false := ⟨Group229.side17718,Group229.side17718_sound⟩

def tree11 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 343000000000000000000000000
(.left false 250000000000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t17099 t20624)
(.stop 63 t17099 t20625))
(.right false 171500000000000000000000000
(.stop 63 t17102 t20624)
(.left false 375000000000000000000000000
(.stop 63 t17103 t20625)
(.right false 257250000000000000000000000
(.stop 63 t17104 t20626)
(.stop 63 t17104 t20627)))))
(.left false 250000000000000000000000000
(.right false 514500000000000000000000000
(.stop 95 t17099 t20628)
(.left false 125000000000000000000000000
(.stop 63 t17108 t20629)
(.stop 63 t17110 t20629)))
(.right false 514500000000000000000000000
(.left false 375000000000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t17103 t20631)
(.stop 95 t17103 t20630))
(.right true 105000000000000000000000000
(.stop 63 t17104 t20631)
(.stop 95 t17104 t20630)))
(.left false 375000000000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t17103 t20633)
(.stop 95 t17103 t20632))
(.right true 105000000000000000000000000
(.stop 63 t17104 t20633)
(.left true 105000000000000000000000000
(.stop 95 t17116 t20632)
(.stop 95 t17115 t20632)))))))
(.right false 343000000000000000000000000
(.left false 750000000000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t17117 t20624)
(.right false 257250000000000000000000000
(.stop 95 t17117 t20626)
(.right true 105000000000000000000000000
(.stop 95 t17117 t20635)
(.stop 95 t17117 t20634))))
(.right false 171500000000000000000000000
(.stop 63 t17120 t20624)
(.right false 257250000000000000000000000
(.stop 95 t17120 t20626)
(.right true 105000000000000000000000000
(.stop 95 t17120 t20635)
(.stop 95 t17120 t20634)))))
(.left false 750000000000000000000000000
(.right false 514500000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17117 t20631)
(.left true 105000000000000000000000000
(.stop 95 t17119 t20630)
(.right false 428750000000000000000000000
(.stop 95 t17118 t20636)
(.stop 95 t17118 t20637))))
(.right true 105000000000000000000000000
(.stop 95 t17117 t20633)
(.left true 105000000000000000000000000
(.stop 95 t17119 t20632)
(.left false 625000000000000000000000000
(.stop 95 t17125 t20632)
(.stop 95 t17126 t20632)))))
(.right false 514500000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17120 t20631)
(.left true 105000000000000000000000000
(.stop 95 t17128 t20630)
(.right false 428750000000000000000000000
(.stop 95 t17127 t20636)
(.stop 95 t17127 t20637))))
(.right true 105000000000000000000000000
(.stop 95 t17120 t20633)
(.left true 105000000000000000000000000
(.stop 95 t17128 t20632)
(.right true 131250000000000000000000000
(.stop 95 t17127 t20639)
(.stop 95 t17127 t20638))))))))

theorem tree11_ok : Route.test 92 359 61251772749119 tree11 x1 y1 = true := by
  decide +kernel

def tree10 : Route gx gy :=
(.left false 500000000000000000000000000
(.right false 343000000000000000000000000
(.left false 250000000000000000000000000
(.right false 171500000000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t17099 t20640)
(.left false 125000000000000000000000000
(.stop 95 t17108 t20641)
(.right true 163750000000000000000000000
(.stop 63 t17110 t20642)
(.stop 95 t17110 t20643))))
(.right false 257250000000000000000000000
(.left false 125000000000000000000000000
(.stop 127 t17108 t20644)
(.right true 163750000000000000000000000
(.stop 63 t17110 t20645)
(.right false 214375000000000000000000000
(.stop 95 t17110 t20646)
(.stop 127 t17110 t20647))))
(.left false 125000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17108 t20648)
(.stop 127 t17108 t20649))
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17139 t20648)
(.right false 300125000000000000000000000
(.stop 95 t17139 t20650)
(.stop 95 t17139 t20651)))
(.right true 163750000000000000000000000
(.stop 63 t17140 t20648)
(.right false 300125000000000000000000000
(.stop 127 t17140 t20650)
(.stop 159 t17140 t20651)))))))
(.right false 171500000000000000000000000
(.left false 375000000000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t17103 t20640)
(.right true 163750000000000000000000000
(.stop 63 t17103 t20642)
(.right false 128625000000000000000000000
(.stop 95 t17103 t20652)
(.stop 95 t17103 t20653))))
(.right false 85750000000000000000000000
(.stop 127 t17104 t20640)
(.right true 163750000000000000000000000
(.stop 63 t17104 t20642)
(.right false 128625000000000000000000000
(.stop 95 t17104 t20652)
(.left true 105000000000000000000000000
(.stop 95 t17116 t20653)
(.stop 95 t17115 t20653))))))
(.right false 257250000000000000000000000
(.left false 375000000000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17103 t20654)
(.left true 105000000000000000000000000
(.stop 95 t17150 t20646)
(.stop 95 t17148 t20646)))
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17150 t20655)
(.stop 95 t17150 t20647))
(.right true 163750000000000000000000000
(.stop 63 t17148 t20655)
(.left false 312500000000000000000000000
(.stop 95 t17153 t20647)
(.stop 127 t17154 t20647)))))
(.right false 214375000000000000000000000
(.left true 105000000000000000000000000
(.stop 127 t17116 t20656)
(.right true 163750000000000000000000000
(.stop 63 t17115 t20654)
(.stop 127 t17115 t20646)))
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17116 t20655)
(.stop 127 t17116 t20647))
(.right true 163750000000000000000000000
(.stop 63 t17115 t20655)
(.right true 193437500000000000000000000
(.stop 95 t17115 t20657)
(.stop 127 t17115 t20658))))))
(.left false 375000000000000000000000000
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17150 t20648)
(.right false 300125000000000000000000000
(.stop 127 t17150 t20650)
(.left true 61250000000000000000000000
(.stop 95 t17172 t20651)
(.stop 127 t17171 t20651))))
(.right true 163750000000000000000000000
(.stop 63 t17148 t20648)
(.right false 300125000000000000000000000
(.left false 312500000000000000000000000
(.stop 127 t17153 t20650)
(.stop 127 t17154 t20650))
(.left false 312500000000000000000000000
(.stop 127 t17153 t20651)
(.stop 159 t17154 t20651)))))
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17116 t20648)
(.left true 61250000000000000000000000
(.stop 127 t17158 t20649)
(.right false 300125000000000000000000000
(.stop 127 t17157 t20650)
(.stop 127 t17157 t20651))))
(.right true 163750000000000000000000000
(.stop 95 t17115 t20648)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17115 t20659)
(.stop 127 t17115 t20660))
(.right true 193437500000000000000000000
(.stop 95 t17115 t20661)
(.stop 159 t17115 t20662)))))))))
(.right false 514500000000000000000000000
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17108 t20663)
(.left false 62500000000000000000000000
(.stop 95 t17161 t20664)
(.stop 127 t17163 t20664)))
(.left false 62500000000000000000000000
(.stop 127 t17161 t20665)
(.right true 163750000000000000000000000
(.stop 63 t17163 t20666)
(.stop 127 t17163 t20667))))
(.right false 428750000000000000000000000
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17139 t20663)
(.left true 105000000000000000000000000
(.stop 127 t17182 t20664)
(.stop 127 t17181 t20664)))
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17165 t20663)
(.stop 159 t17165 t20664))
(.right true 163750000000000000000000000
(.stop 63 t17164 t20663)
(.stop 191 t17164 t20664))))
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17139 t20666)
(.left true 105000000000000000000000000
(.stop 127 t17182 t20667)
(.stop 127 t17181 t20667)))
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17165 t20666)
(.stop 159 t17165 t20667))
(.right true 163750000000000000000000000
(.stop 63 t17164 t20666)
(.stop 159 t17164 t20667))))))
(.left false 375000000000000000000000000
(.right false 428750000000000000000000000
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17150 t20663)
(.left true 61250000000000000000000000
(.stop 127 t17172 t20664)
(.left false 312500000000000000000000000
(.stop 127 t17185 t20664)
(.stop 127 t17186 t20664))))
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17153 t20663)
(.right true 193437500000000000000000000
(.stop 95 t17153 t20668)
(.stop 127 t17153 t20669)))
(.right true 163750000000000000000000000
(.stop 63 t17154 t20663)
(.right true 193437500000000000000000000
(.stop 95 t17154 t20668)
(.stop 159 t17154 t20669)))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17172 t20666)
(.stop 127 t17172 t20667))
(.right true 163750000000000000000000000
(.stop 63 t17171 t20666)
(.left false 312500000000000000000000000
(.stop 127 t17185 t20667)
(.stop 127 t17186 t20667))))
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17153 t20666)
(.right true 193437500000000000000000000
(.stop 95 t17153 t20670)
(.stop 127 t17153 t20671)))
(.right true 163750000000000000000000000
(.stop 95 t17154 t20666)
(.right true 193437500000000000000000000
(.stop 95 t17154 t20670)
(.stop 159 t17154 t20671))))))
(.right false 428750000000000000000000000
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17158 t20663)
(.stop 127 t17158 t20664))
(.right true 163750000000000000000000000
(.stop 63 t17157 t20663)
(.right true 193437500000000000000000000
(.stop 95 t17157 t20668)
(.stop 127 t17157 t20669))))
(.right true 163750000000000000000000000
(.stop 95 t17115 t20663)
(.right true 193437500000000000000000000
(.stop 95 t17115 t20668)
(.right false 385875000000000000000000000
(.stop 191 t17115 t20672)
(.left false 437500000000000000000000000
(.stop 127 t17177 t20673)
(.stop 127 t17178 t20673))))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17158 t20666)
(.stop 127 t17158 t20667))
(.right true 163750000000000000000000000
(.stop 95 t17157 t20666)
(.right true 193437500000000000000000000
(.stop 95 t17157 t20670)
(.stop 127 t17157 t20671))))
(.right true 163750000000000000000000000
(.stop 95 t17115 t20666)
(.right true 193437500000000000000000000
(.stop 95 t17115 t20670)
(.left false 437500000000000000000000000
(.stop 191 t17177 t20671)
(.left true 131250000000000000000000000
(.stop 159 t20674 t20671)
(.stop 159 t17188 t20671)))))))))
(.left false 250000000000000000000000000
(.left false 125000000000000000000000000
(.right false 600250000000000000000000000
(.left false 62500000000000000000000000
(.stop 127 t17161 t20675)
(.stop 127 t17163 t20675))
(.left false 62500000000000000000000000
(.stop 95 t17161 t20676)
(.stop 127 t17163 t20676)))
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.left true 105000000000000000000000000
(.stop 159 t17182 t20675)
(.stop 159 t17181 t20675))
(.left true 105000000000000000000000000
(.stop 127 t17182 t20676)
(.stop 127 t17181 t20676)))
(.right false 600250000000000000000000000
(.left true 105000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17165 t20677)
(.stop 127 t17165 t20678))
(.right true 163750000000000000000000000
(.stop 63 t17164 t20677)
(.stop 127 t17164 t20678)))
(.left true 105000000000000000000000000
(.stop 159 t17165 t20676)
(.stop 159 t17164 t20676)))))
(.left false 375000000000000000000000000
(.left true 105000000000000000000000000
(.right false 600250000000000000000000000
(.left true 61250000000000000000000000
(.stop 159 t17172 t20675)
(.left false 312500000000000000000000000
(.stop 159 t17185 t20675)
(.stop 159 t17186 t20675)))
(.left true 61250000000000000000000000
(.stop 127 t17172 t20676)
(.left false 312500000000000000000000000
(.stop 127 t17185 t20676)
(.stop 127 t17186 t20676))))
(.left false 312500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17153 t20677)
(.stop 159 t17153 t20678))
(.stop 159 t17153 t20676))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17154 t20677)
(.right true 193437500000000000000000000
(.stop 95 t17154 t20679)
(.stop 159 t17154 t20680)))
(.right true 163750000000000000000000000
(.stop 95 t17154 t20681)
(.stop 159 t17154 t20682)))))
(.left true 105000000000000000000000000
(.right false 600250000000000000000000000
(.left true 61250000000000000000000000
(.stop 159 t17158 t20675)
(.right true 163750000000000000000000000
(.stop 95 t17157 t20677)
(.stop 159 t17157 t20678)))
(.left true 61250000000000000000000000
(.stop 127 t17158 t20676)
(.stop 159 t17157 t20676)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17115 t20677)
(.left true 131250000000000000000000000
(.left false 437500000000000000000000000
(.stop 159 t20683 t20678)
(.stop 159 t20674 t20678))
(.left false 437500000000000000000000000
(.stop 159 t17187 t20678)
(.stop 191 t17188 t20678))))
(.right true 163750000000000000000000000
(.stop 95 t17115 t20681)
(.left true 131250000000000000000000000
(.stop 191 t17189 t20682)
(.stop 191 t17191 t20682)))))))))
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 750000000000000000000000000
(.right false 85750000000000000000000000
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17193 t20684)
(.stop 95 t17193 t20685))
(.right true 163750000000000000000000000
(.stop 63 t17196 t20684)
(.stop 95 t17196 t20685)))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17193 t20642)
(.right false 128625000000000000000000000
(.stop 95 t17193 t20652)
(.left true 105000000000000000000000000
(.stop 95 t17204 t20653)
(.stop 95 t17125 t20653))))
(.right true 163750000000000000000000000
(.stop 63 t17196 t20642)
(.right false 128625000000000000000000000
(.stop 127 t17196 t20652)
(.left true 105000000000000000000000000
(.stop 95 t17197 t20653)
(.stop 95 t17126 t20653))))))
(.right false 85750000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t20686 t20684)
(.stop 127 t20686 t20685))
(.left true 105000000000000000000000000
(.stop 95 t17201 t20640)
(.stop 127 t17200 t20640)))
(.left true 105000000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17199 t20642)
(.stop 95 t17199 t20643))
(.right true 163750000000000000000000000
(.stop 63 t17201 t20642)
(.stop 95 t17201 t20643)))
(.right false 128625000000000000000000000
(.left false 875000000000000000000000000
(.stop 127 t17198 t20687)
(.stop 127 t17200 t20687))
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17198 t20688)
(.stop 127 t17198 t20653))
(.right true 163750000000000000000000000
(.stop 63 t17200 t20688)
(.stop 127 t17200 t20653)))))))
(.left false 750000000000000000000000000
(.right false 257250000000000000000000000
(.left true 105000000000000000000000000
(.left false 625000000000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17204 t20654)
(.stop 95 t17204 t20646))
(.right true 163750000000000000000000000
(.stop 63 t17204 t20655)
(.stop 127 t17204 t20647)))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17197 t20654)
(.stop 95 t17197 t20646))
(.right true 163750000000000000000000000
(.stop 63 t17197 t20655)
(.stop 127 t17197 t20647))))
(.right false 214375000000000000000000000
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17125 t20654)
(.stop 127 t17125 t20646))
(.right true 163750000000000000000000000
(.stop 63 t17126 t20654)
(.stop 159 t17126 t20646)))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17125 t20655)
(.right true 193437500000000000000000000
(.stop 95 t17125 t20657)
(.stop 127 t17125 t20658)))
(.right true 163750000000000000000000000
(.stop 63 t17126 t20655)
(.right true 193437500000000000000000000
(.stop 95 t17126 t20657)
(.stop 127 t17126 t20658))))))
(.left true 105000000000000000000000000
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17204 t20648)
(.left true 61250000000000000000000000
(.stop 127 t17208 t20649)
(.right false 300125000000000000000000000
(.stop 127 t17207 t20650)
(.stop 127 t17207 t20651))))
(.right true 163750000000000000000000000
(.stop 63 t17197 t20648)
(.left true 61250000000000000000000000
(.stop 127 t17210 t20649)
(.right false 300125000000000000000000000
(.stop 127 t17209 t20650)
(.stop 127 t17209 t20651)))))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17125 t20648)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17125 t20659)
(.stop 127 t17125 t20660))
(.right true 193437500000000000000000000
(.stop 95 t17125 t20661)
(.stop 159 t17125 t20662))))
(.right true 163750000000000000000000000
(.stop 95 t17126 t20648)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17126 t20659)
(.stop 127 t17126 t20660))
(.right true 193437500000000000000000000
(.stop 95 t17126 t20661)
(.stop 159 t17126 t20662)))))))
(.right false 257250000000000000000000000
(.left true 105000000000000000000000000
(.right false 214375000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17199 t20654)
(.stop 95 t17199 t20646))
(.right true 163750000000000000000000000
(.stop 63 t17201 t20654)
(.stop 95 t17201 t20646)))
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17199 t20655)
(.stop 127 t17199 t20647))
(.right true 163750000000000000000000000
(.stop 63 t17201 t20655)
(.stop 127 t17201 t20647))))
(.right false 214375000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17198 t20654)
(.stop 159 t17198 t20646))
(.right true 163750000000000000000000000
(.stop 63 t17200 t20654)
(.stop 159 t17200 t20646)))
(.right true 163750000000000000000000000
(.stop 95 t17127 t20655)
(.left false 875000000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17198 t20657)
(.stop 127 t17198 t20658))
(.right true 193437500000000000000000000
(.stop 95 t17200 t20657)
(.stop 127 t17200 t20658))))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17214 t20648)
(.left false 875000000000000000000000000
(.stop 127 t17223 t20649)
(.stop 127 t17224 t20649)))
(.right true 163750000000000000000000000
(.stop 95 t17211 t20648)
(.left false 875000000000000000000000000
(.right false 300125000000000000000000000
(.stop 127 t17212 t20650)
(.stop 127 t17212 t20651))
(.right false 300125000000000000000000000
(.stop 127 t17213 t20650)
(.stop 127 t17213 t20651)))))
(.right true 163750000000000000000000000
(.stop 95 t17127 t20648)
(.right false 300125000000000000000000000
(.left false 875000000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17198 t20659)
(.stop 127 t17198 t20660))
(.right true 193437500000000000000000000
(.stop 95 t17200 t20659)
(.stop 127 t17200 t20660)))
(.left false 875000000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17198 t20661)
(.stop 159 t17198 t20662))
(.right true 193437500000000000000000000
(.stop 95 t17200 t20661)
(.stop 159 t17200 t20662)))))))))
(.right false 514500000000000000000000000
(.left false 750000000000000000000000000
(.right false 428750000000000000000000000
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17208 t20663)
(.stop 127 t17208 t20664))
(.right true 163750000000000000000000000
(.stop 63 t17210 t20663)
(.stop 127 t17210 t20664)))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17207 t20663)
(.right true 193437500000000000000000000
(.stop 95 t17207 t20668)
(.stop 127 t17207 t20669)))
(.right true 163750000000000000000000000
(.stop 95 t17209 t20663)
(.right true 193437500000000000000000000
(.stop 95 t17209 t20668)
(.stop 127 t17209 t20669)))))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17125 t20663)
(.right true 193437500000000000000000000
(.stop 95 t17125 t20668)
(.right false 385875000000000000000000000
(.stop 191 t17125 t20672)
(.left true 131250000000000000000000000
(.stop 159 t17216 t20673)
(.stop 159 t17215 t20673)))))
(.right true 163750000000000000000000000
(.stop 95 t17126 t20663)
(.right true 193437500000000000000000000
(.stop 95 t17126 t20668)
(.right false 385875000000000000000000000
(.stop 191 t17126 t20672)
(.left true 131250000000000000000000000
(.stop 159 t17218 t20673)
(.stop 159 t17217 t20673)))))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17208 t20666)
(.stop 127 t17208 t20667))
(.right true 163750000000000000000000000
(.stop 63 t17210 t20666)
(.stop 127 t17210 t20667)))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17207 t20666)
(.stop 191 t17207 t20667))
(.right true 163750000000000000000000000
(.stop 95 t17209 t20666)
(.stop 191 t17209 t20667))))
(.left false 625000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17125 t20666)
(.right true 193437500000000000000000000
(.stop 95 t17125 t20670)
(.left true 131250000000000000000000000
(.stop 191 t17216 t20671)
(.right false 471625000000000000000000000
(.stop 159 t17215 t20689)
(.stop 159 t17215 t20690)))))
(.right true 163750000000000000000000000
(.stop 95 t17126 t20666)
(.left true 131250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17218 t20670)
(.stop 191 t17218 t20671))
(.right true 193437500000000000000000000
(.stop 95 t17217 t20670)
(.stop 319 t17217 t20671)))))))
(.right false 428750000000000000000000000
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17214 t20663)
(.left false 875000000000000000000000000
(.stop 127 t17223 t20664)
(.stop 127 t17224 t20664)))
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17212 t20663)
(.right true 193437500000000000000000000
(.stop 95 t17212 t20668)
(.stop 127 t17212 t20669)))
(.right true 163750000000000000000000000
(.stop 95 t17213 t20663)
(.right true 193437500000000000000000000
(.stop 95 t17213 t20668)
(.stop 127 t17213 t20669)))))
(.right true 163750000000000000000000000
(.stop 95 t17127 t20663)
(.left false 875000000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17198 t20668)
(.right false 385875000000000000000000000
(.stop 191 t17198 t20672)
(.left true 131250000000000000000000000
(.stop 159 t17220 t20673)
(.stop 159 t17219 t20673))))
(.right true 193437500000000000000000000
(.stop 95 t17200 t20668)
(.right false 385875000000000000000000000
(.stop 159 t17200 t20672)
(.left true 131250000000000000000000000
(.stop 159 t17222 t20673)
(.stop 159 t17221 t20673)))))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17214 t20666)
(.left false 875000000000000000000000000
(.stop 127 t17223 t20667)
(.stop 127 t17224 t20667)))
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17212 t20666)
(.stop 191 t17212 t20667))
(.right true 163750000000000000000000000
(.stop 95 t17213 t20666)
(.stop 191 t17213 t20667))))
(.right true 163750000000000000000000000
(.stop 95 t17127 t20666)
(.left false 875000000000000000000000000
(.left true 131250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17220 t20670)
(.stop 191 t17220 t20671))
(.right true 193437500000000000000000000
(.stop 95 t17219 t20670)
(.stop 255 t17219 t20671)))
(.left true 131250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17222 t20670)
(.stop 191 t17222 t20671))
(.right true 193437500000000000000000000
(.stop 95 t17221 t20670)
(.stop 255 t17221 t20671))))))))
(.left false 750000000000000000000000000
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right false 600250000000000000000000000
(.left false 625000000000000000000000000
(.stop 159 t17208 t20675)
(.stop 191 t17210 t20675))
(.left false 625000000000000000000000000
(.stop 127 t17208 t20676)
(.stop 127 t17210 t20676)))
(.left false 625000000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17207 t20677)
(.stop 159 t17207 t20678))
(.stop 159 t17207 t20676))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17209 t20677)
(.stop 159 t17209 t20678))
(.stop 159 t17209 t20676))))
(.left false 625000000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17125 t20677)
(.left true 131250000000000000000000000
(.stop 319 t17216 t20678)
(.right true 193437500000000000000000000
(.stop 95 t17215 t20679)
(.stop 191 t17215 t20680))))
(.left true 131250000000000000000000000
(.stop 255 t17216 t20676)
(.right true 163750000000000000000000000
(.stop 95 t17215 t20681)
(.stop 191 t17215 t20682))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17126 t20677)
(.left true 131250000000000000000000000
(.stop 255 t17218 t20678)
(.right true 193437500000000000000000000
(.stop 95 t17217 t20679)
(.stop 159 t17217 t20680))))
(.left true 131250000000000000000000000
(.stop 255 t17218 t20676)
(.right true 163750000000000000000000000
(.stop 95 t17217 t20681)
(.stop 191 t17217 t20682))))))
(.left true 105000000000000000000000000
(.left true 61250000000000000000000000
(.right false 600250000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17223 t20677)
(.stop 127 t17223 t20678))
(.right true 163750000000000000000000000
(.stop 95 t17224 t20677)
(.stop 127 t17224 t20678)))
(.left false 875000000000000000000000000
(.stop 159 t17223 t20676)
(.stop 159 t17224 t20676)))
(.right false 600250000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17212 t20677)
(.stop 159 t17212 t20678))
(.right true 163750000000000000000000000
(.stop 95 t17213 t20677)
(.stop 159 t17213 t20678)))
(.left false 875000000000000000000000000
(.stop 159 t17212 t20676)
(.stop 159 t17213 t20676))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17127 t20677)
(.left true 131250000000000000000000000
(.left false 875000000000000000000000000
(.stop 255 t17220 t20678)
(.stop 255 t17222 t20678))
(.left false 875000000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17219 t20679)
(.stop 159 t17219 t20680))
(.right true 193437500000000000000000000
(.stop 95 t17221 t20679)
(.stop 159 t17221 t20680)))))
(.left true 131250000000000000000000000
(.left false 875000000000000000000000000
(.stop 255 t17220 t20676)
(.stop 255 t17222 t20676))
(.right true 163750000000000000000000000
(.stop 95 t17227 t20681)
(.left false 875000000000000000000000000
(.stop 191 t17219 t20682)
(.stop 191 t17221 t20682))))))))))

theorem tree10_ok : Route.test 92 359 61251772749119 tree10 x1 y0 = true := by
  decide +kernel

def tree01 : Route gx gy :=
(.left false 500000000000000000000000000
(.left true 1355000000000000000000000000
(.left false 250000000000000000000000000
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.left false 125000000000000000000000000
(.right false 171500000000000000000000000
(.stop 95 t20691 t20624)
(.left true 215937500000000000000000000
(.stop 63 t17228 t20625)
(.stop 95 t17229 t20625)))
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t17230 t20624)
(.stop 63 t17231 t20624))
(.left true 215937500000000000000000000
(.stop 95 t17230 t20625)
(.left true 310859375000000000000000000
(.stop 63 t17232 t20625)
(.stop 63 t17233 t20625)))))
(.left false 125000000000000000000000000
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t17228 t20628)
(.left true 310859375000000000000000000
(.stop 63 t17234 t20628)
(.stop 63 t17235 t20628)))
(.left true 215937500000000000000000000
(.stop 95 t17228 t20629)
(.left true 310859375000000000000000000
(.stop 63 t17234 t20629)
(.stop 63 t17235 t20629))))
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t17230 t20631)
(.stop 95 t17230 t20630))
(.left true 310859375000000000000000000
(.stop 191 t17232 t20628)
(.left false 187500000000000000000000000
(.stop 63 t17238 t20628)
(.stop 63 t17239 t20628))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t17230 t20633)
(.stop 95 t17230 t20632))
(.left true 310859375000000000000000000
(.left false 187500000000000000000000000
(.stop 63 t17236 t20629)
(.stop 95 t17237 t20629))
(.left false 187500000000000000000000000
(.stop 63 t17238 t20629)
(.stop 95 t17239 t20629)))))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.left false 125000000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t17240 t20692)
(.stop 47 t17242 t20692))
(.left true 614609375000000000000000000
(.stop 95 t17243 t20692)
(.stop 47 t17244 t20692)))
(.left false 125000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t17240 t20628)
(.stop 47 t17242 t20628))
(.left true 614609375000000000000000000
(.stop 63 t17240 t20629)
(.stop 47 t17242 t20629)))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.stop 63 t17243 t20628)
(.stop 47 t17244 t20628))
(.left true 614609375000000000000000000
(.stop 95 t17243 t20629)
(.stop 63 t17244 t20629)))))
(.right false 343000000000000000000000000
(.left false 125000000000000000000000000
(.stop 47 t17249 t20692)
(.stop 47 t20693 t20692))
(.left false 125000000000000000000000000
(.left true 1070234375000000000000000000
(.stop 47 t17252 t20694)
(.stop 31 t17254 t20694))
(.left true 1070234375000000000000000000
(.stop 63 t17250 t20694)
(.stop 31 t17251 t20694))))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.left false 375000000000000000000000000
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t17255 t20624)
(.left true 310859375000000000000000000
(.stop 63 t17256 t20624)
(.stop 63 t17257 t20624)))
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.stop 63 t17255 t20626)
(.stop 95 t17255 t20627))
(.left true 310859375000000000000000000
(.right false 257250000000000000000000000
(.stop 63 t17256 t20626)
(.stop 95 t17256 t20627))
(.left false 312500000000000000000000000
(.stop 63 t17258 t20625)
(.stop 95 t17259 t20625)))))
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t17260 t20624)
(.left true 310859375000000000000000000
(.stop 63 t17261 t20624)
(.stop 95 t20695 t20624)))
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.stop 63 t17260 t20626)
(.stop 95 t17260 t20627))
(.right false 257250000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t17261 t20626)
(.stop 95 t20695 t20626))
(.left true 310859375000000000000000000
(.stop 95 t17261 t20627)
(.left false 437500000000000000000000000
(.stop 95 t17262 t20627)
(.stop 95 t17263 t20627)))))))
(.left false 375000000000000000000000000
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17255 t20631)
(.stop 95 t17255 t20630))
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17256 t20631)
(.left false 312500000000000000000000000
(.stop 95 t17266 t20630)
(.stop 95 t17267 t20630)))
(.left false 312500000000000000000000000
(.stop 95 t17258 t20628)
(.right true 105000000000000000000000000
(.stop 95 t17259 t20631)
(.stop 95 t17259 t20630)))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17255 t20633)
(.stop 95 t17255 t20632))
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17256 t20633)
(.left false 312500000000000000000000000
(.stop 95 t17266 t20632)
(.stop 95 t17267 t20632)))
(.left false 312500000000000000000000000
(.stop 191 t17258 t20629)
(.right true 105000000000000000000000000
(.stop 95 t17259 t20633)
(.stop 95 t17259 t20632))))))
(.right false 514500000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17260 t20631)
(.stop 95 t17260 t20630))
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17261 t20631)
(.right false 428750000000000000000000000
(.stop 95 t17261 t20636)
(.stop 95 t17261 t20637)))
(.right true 105000000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t17262 t20631)
(.stop 95 t17263 t20631))
(.left false 437500000000000000000000000
(.stop 127 t17262 t20630)
(.right false 428750000000000000000000000
(.stop 95 t17263 t20636)
(.stop 95 t17263 t20637))))))
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17260 t20633)
(.stop 95 t17260 t20632))
(.left true 310859375000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17261 t20633)
(.left false 437500000000000000000000000
(.stop 95 t17270 t20632)
(.stop 95 t17271 t20632)))
(.right true 105000000000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t17262 t20633)
(.stop 95 t17263 t20633))
(.left false 437500000000000000000000000
(.stop 127 t17262 t20632)
(.left true 372558593750000000000000000
(.stop 95 t17274 t20632)
(.stop 95 t17275 t20632)))))))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.left false 375000000000000000000000000
(.left true 614609375000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t17278 t20624)
(.left false 312500000000000000000000000
(.stop 63 t17279 t20625)
(.stop 63 t17280 t20625)))
(.right false 171500000000000000000000000
(.stop 47 t17281 t20624)
(.stop 63 t17281 t20625)))
(.left true 614609375000000000000000000
(.right false 171500000000000000000000000
(.stop 95 t20696 t20624)
(.left false 437500000000000000000000000
(.stop 95 t17284 t20625)
(.right false 257250000000000000000000000
(.stop 63 t17285 t20626)
(.stop 95 t17285 t20627))))
(.right false 171500000000000000000000000
(.stop 63 t20697 t20624)
(.left false 437500000000000000000000000
(.stop 63 t17288 t20625)
(.stop 95 t17289 t20625)))))
(.left false 375000000000000000000000000
(.left true 614609375000000000000000000
(.right false 514500000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t17279 t20628)
(.stop 95 t17280 t20628))
(.left false 312500000000000000000000000
(.stop 95 t17279 t20629)
(.left true 524433593750000000000000000
(.stop 95 t17292 t20629)
(.stop 63 t17293 t20629))))
(.right false 514500000000000000000000000
(.left false 312500000000000000000000000
(.stop 47 t17282 t20628)
(.stop 63 t17283 t20628))
(.left false 312500000000000000000000000
(.stop 63 t17282 t20629)
(.stop 63 t17283 t20629))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.right true 105000000000000000000000000
(.stop 63 t17284 t20631)
(.stop 95 t17284 t20630))
(.right true 105000000000000000000000000
(.stop 95 t17285 t20631)
(.left true 524433593750000000000000000
(.stop 95 t17286 t20630)
(.stop 95 t17287 t20630))))
(.left false 437500000000000000000000000
(.stop 95 t17288 t20628)
(.left true 714277343750000000000000000
(.stop 95 t17290 t20628)
(.stop 63 t17291 t20628))))
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17284 t20633)
(.left true 524433593750000000000000000
(.stop 95 t17298 t20632)
(.stop 95 t17299 t20632)))
(.right true 105000000000000000000000000
(.stop 127 t17285 t20633)
(.left true 524433593750000000000000000
(.stop 95 t17286 t20632)
(.stop 95 t17287 t20632))))
(.left false 437500000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t17300 t20629)
(.stop 63 t17301 t20629))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 63 t17290 t20633)
(.stop 95 t17290 t20632))
(.stop 63 t17291 t20629)))))))
(.left false 375000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.stop 47 t17304 t20692)
(.stop 31 t17305 t20692))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t17304 t20628)
(.stop 47 t17304 t20629))
(.stop 47 t17305 t20694)))
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.stop 47 t17938 t20624)
(.stop 47 t17938 t20625))
(.stop 47 t17308 t20692))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 437500000000000000000000000
(.stop 47 t17306 t20628)
(.stop 47 t17307 t20628))
(.left false 437500000000000000000000000
(.stop 47 t17306 t20629)
(.stop 63 t17307 t20629)))
(.stop 47 t17308 t20694)))))))
(.left true 2873750000000000000000000000
(.left false 250000000000000000000000000
(.left true 2038437500000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t17311 t20692)
(.left false 125000000000000000000000000
(.stop 31 t17312 t20694)
(.stop 31 t17313 t20694)))
(.stop 23 t17314 t20698))
(.left true 2038437500000000000000000000
(.left false 375000000000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t17316 t20692)
(.stop 31 t17316 t20694))
(.right false 343000000000000000000000000
(.stop 31 t17317 t20692)
(.stop 47 t17317 t20694)))
(.stop 31 t20699 t20698)))
(.left false 250000000000000000000000000
(.left true 3860937500000000000000000000
(.stop 23 t17320 t20698)
(.stop 15 t17321 t20698))
(.left true 3860937500000000000000000000
(.stop 23 t17322 t20698)
(.stop 15 t17323 t20698)))))
(.left true 1355000000000000000000000000
(.left false 750000000000000000000000000
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t17324 t20624)
(.left true 310859375000000000000000000
(.stop 95 t17325 t20624)
(.right false 85750000000000000000000000
(.stop 95 t17326 t20700)
(.stop 95 t17326 t20701))))
(.left true 215937500000000000000000000
(.stop 63 t17331 t20624)
(.right false 85750000000000000000000000
(.left true 310859375000000000000000000
(.stop 63 t17332 t20700)
(.stop 95 t17333 t20700))
(.left true 310859375000000000000000000
(.stop 95 t17332 t20701)
(.stop 95 t17333 t20701)))))
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.stop 95 t17324 t20626)
(.stop 95 t17324 t20627))
(.right false 257250000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t17325 t20626)
(.right true 105000000000000000000000000
(.stop 95 t17326 t20703)
(.stop 95 t17326 t20702)))
(.left true 310859375000000000000000000
(.stop 95 t17325 t20627)
(.right true 105000000000000000000000000
(.stop 95 t17326 t20635)
(.stop 127 t17326 t20634)))))
(.right false 257250000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t17331 t20626)
(.left true 310859375000000000000000000
(.stop 95 t17332 t20626)
(.right true 105000000000000000000000000
(.stop 95 t17333 t20703)
(.stop 95 t17333 t20702))))
(.left true 215937500000000000000000000
(.stop 95 t17331 t20627)
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t17332 t20635)
(.stop 127 t17333 t20635))
(.left true 310859375000000000000000000
(.stop 95 t17332 t20634)
(.stop 127 t17333 t20634)))))))
(.right false 514500000000000000000000000
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17324 t20631)
(.stop 95 t17324 t20630))
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t17325 t20631)
(.right true 61250000000000000000000000
(.stop 95 t17326 t20705)
(.stop 159 t17326 t20704)))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t17325 t20636)
(.stop 95 t17325 t20637))
(.right false 428750000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t17328 t20636)
(.stop 95 t17330 t20636))
(.left false 562500000000000000000000000
(.stop 95 t17328 t20637)
(.stop 127 t17330 t20637))))))
(.right true 105000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t17331 t20631)
(.left true 310859375000000000000000000
(.stop 127 t17332 t20631)
(.right true 61250000000000000000000000
(.stop 95 t17333 t20705)
(.stop 159 t17333 t20704))))
(.left true 215937500000000000000000000
(.stop 127 t17331 t20630)
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t17332 t20636)
(.stop 95 t17332 t20637))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t17342 t20636)
(.stop 127 t17343 t20636))
(.left true 372558593750000000000000000
(.stop 95 t17342 t20637)
(.stop 127 t17343 t20637)))))))
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17324 t20633)
(.stop 95 t17324 t20632))
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t17325 t20633)
(.right true 61250000000000000000000000
(.stop 95 t17326 t20707)
(.stop 127 t17326 t20706)))
(.left true 310859375000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t17325 t20639)
(.stop 127 t17325 t20638))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t17338 t20632)
(.stop 95 t17339 t20632))
(.left true 372558593750000000000000000
(.stop 95 t17340 t20632)
(.stop 127 t17341 t20632))))))
(.right true 105000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t17331 t20633)
(.left true 310859375000000000000000000
(.stop 127 t17332 t20633)
(.right true 61250000000000000000000000
(.stop 95 t17333 t20707)
(.stop 127 t17333 t20706))))
(.left true 215937500000000000000000000
(.stop 95 t17331 t20632)
(.left true 310859375000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t17332 t20639)
(.stop 127 t17332 t20638))
(.left true 372558593750000000000000000
(.right true 131250000000000000000000000
(.stop 127 t17342 t20639)
(.stop 127 t17342 t20638))
(.right true 131250000000000000000000000
(.stop 127 t17343 t20639)
(.stop 191 t17343 t20638)))))))))
(.left true 823437500000000000000000000
(.right false 343000000000000000000000000
(.left false 625000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t17348 t20624)
(.stop 127 t17349 t20624))
(.left false 562500000000000000000000000
(.stop 63 t17352 t20624)
(.stop 95 t20708 t20624)))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t17348 t20626)
(.left true 524433593750000000000000000
(.stop 95 t17350 t20626)
(.stop 95 t17351 t20626)))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17355 t20627)
(.stop 95 t17356 t20627))
(.right true 105000000000000000000000000
(.stop 95 t17349 t20635)
(.stop 127 t17349 t20634))))
(.left false 562500000000000000000000000
(.right false 257250000000000000000000000
(.stop 63 t17352 t20626)
(.stop 95 t17352 t20627))
(.right false 257250000000000000000000000
(.stop 95 t20708 t20626)
(.left true 714277343750000000000000000
(.stop 95 t17353 t20627)
(.stop 63 t17354 t20627))))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t20709 t20700)
(.stop 95 t20710 t20700))
(.left false 687500000000000000000000000
(.stop 95 t20709 t20701)
(.stop 159 t20710 t20701)))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t17365 t20624)
(.stop 63 t17366 t20624))
(.left true 714277343750000000000000000
(.stop 95 t17367 t20624)
(.stop 95 t17370 t20624))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17359 t20626)
(.stop 95 t17360 t20626))
(.right true 105000000000000000000000000
(.stop 127 t20710 t20703)
(.left true 524433593750000000000000000
(.stop 95 t17361 t20702)
(.stop 95 t17362 t20702))))
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t20709 t20635)
(.left true 524433593750000000000000000
(.stop 95 t17361 t20635)
(.stop 95 t17362 t20635)))
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17359 t20634)
(.stop 95 t17360 t20634))
(.left true 524433593750000000000000000
(.stop 95 t17361 t20634)
(.stop 95 t17362 t20634)))))
(.right false 257250000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t17365 t20626)
(.stop 63 t17366 t20626))
(.left true 714277343750000000000000000
(.stop 95 t17367 t20626)
(.stop 95 t17370 t20626)))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t17365 t20627)
(.stop 95 t17366 t20627))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17367 t20635)
(.stop 95 t17367 t20634))
(.stop 95 t17370 t20627)))))))
(.left false 625000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17355 t20631)
(.stop 95 t17356 t20631))
(.left true 524433593750000000000000000
(.stop 95 t17350 t20631)
(.stop 127 t17351 t20631)))
(.left false 562500000000000000000000000
(.right false 428750000000000000000000000
(.stop 127 t17348 t20636)
(.left true 524433593750000000000000000
(.stop 95 t17355 t20637)
(.stop 95 t17356 t20637)))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17350 t20636)
(.stop 95 t17351 t20636))
(.left true 524433593750000000000000000
(.stop 95 t17350 t20637)
(.stop 95 t17351 t20637)))))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 63 t17357 t20631)
(.stop 95 t17357 t20630))
(.stop 95 t17358 t20628))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17353 t20631)
(.stop 159 t17353 t20630))
(.right true 105000000000000000000000000
(.stop 63 t17354 t20631)
(.stop 95 t17354 t20630)))))
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17355 t20633)
(.stop 95 t17356 t20633))
(.right true 61250000000000000000000000
(.stop 95 t17349 t20707)
(.left true 524433593750000000000000000
(.stop 95 t17350 t20706)
(.stop 95 t17351 t20706))))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t17355 t20632)
(.stop 159 t17356 t20632))
(.left true 524433593750000000000000000
(.stop 159 t17350 t20632)
(.right false 600250000000000000000000000
(.stop 127 t17351 t20711)
(.stop 127 t17351 t20712)))))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17357 t20633)
(.stop 95 t17357 t20632))
(.right true 105000000000000000000000000
(.stop 63 t17358 t20633)
(.stop 95 t17358 t20632)))
(.right true 105000000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t17353 t20633)
(.stop 95 t17354 t20633))
(.left true 714277343750000000000000000
(.stop 159 t17353 t20632)
(.stop 127 t17354 t20632))))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.right true 61250000000000000000000000
(.stop 95 t20709 t20705)
(.left true 524433593750000000000000000
(.stop 95 t17359 t20704)
(.stop 95 t17360 t20704)))
(.right true 61250000000000000000000000
(.stop 127 t20710 t20705)
(.left true 524433593750000000000000000
(.stop 95 t17361 t20704)
(.stop 127 t17362 t20704))))
(.right false 428750000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17359 t20636)
(.stop 95 t17360 t20636))
(.left true 524433593750000000000000000
(.stop 95 t17361 t20636)
(.stop 127 t17362 t20636)))
(.left true 524433593750000000000000000
(.left false 687500000000000000000000000
(.stop 95 t17359 t20637)
(.stop 127 t17361 t20637))
(.left false 687500000000000000000000000
(.stop 127 t17360 t20637)
(.stop 127 t17362 t20637)))))
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.stop 127 t17365 t20631)
(.stop 95 t17366 t20631))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t17367 t20705)
(.stop 127 t17367 t20704))
(.stop 191 t17370 t20631)))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.stop 95 t17365 t20636)
(.stop 95 t17365 t20637))
(.right false 428750000000000000000000000
(.stop 95 t17366 t20636)
(.stop 95 t17366 t20637)))
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.stop 95 t17367 t20636)
(.stop 127 t17367 t20637))
(.right false 428750000000000000000000000
(.stop 95 t17370 t20636)
(.stop 95 t17370 t20637))))))
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t20709 t20707)
(.stop 127 t20710 t20707))
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17359 t20706)
(.stop 95 t17360 t20706))
(.left true 524433593750000000000000000
(.stop 95 t17361 t20706)
(.stop 127 t17362 t20706))))
(.left true 524433593750000000000000000
(.left false 687500000000000000000000000
(.right false 600250000000000000000000000
(.stop 127 t17359 t20711)
(.stop 127 t17359 t20712))
(.right true 131250000000000000000000000
(.stop 127 t17361 t20639)
(.stop 159 t17361 t20638)))
(.left false 687500000000000000000000000
(.right false 600250000000000000000000000
(.stop 127 t17360 t20711)
(.stop 159 t17360 t20712))
(.right false 600250000000000000000000000
(.stop 159 t17362 t20711)
(.right true 131250000000000000000000000
(.stop 127 t17362 t20714)
(.stop 159 t17362 t20713))))))
(.right true 105000000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.stop 127 t17365 t20633)
(.stop 95 t17366 t20633))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t17367 t20707)
(.stop 127 t17367 t20706))
(.stop 319 t17370 t20633)))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.stop 127 t17365 t20711)
(.stop 127 t17365 t20712))
(.right false 600250000000000000000000000
(.stop 95 t17366 t20711)
(.stop 127 t17366 t20712)))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.stop 159 t17367 t20711)
(.right true 131250000000000000000000000
(.stop 127 t17367 t20714)
(.stop 159 t17367 t20713)))
(.right false 600250000000000000000000000
(.stop 127 t17370 t20711)
(.stop 127 t17370 t20712)))))))))
(.left false 625000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t20715 t20624)
(.left false 562500000000000000000000000
(.stop 47 t17443 t20625)
(.stop 63 t17444 t20625)))
(.stop 47 t17447 t20692))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t17443 t20628)
(.left true 942089843750000000000000000
(.stop 63 t17445 t20628)
(.stop 47 t17446 t20628)))
(.left false 562500000000000000000000000
(.stop 95 t17443 t20629)
(.left true 942089843750000000000000000
(.stop 95 t17445 t20629)
(.stop 47 t17446 t20629))))
(.right false 514500000000000000000000000
(.stop 47 t17447 t20628)
(.stop 47 t17447 t20629))))
(.right false 343000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t20716 t20624)
(.stop 95 t20717 t20624))
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t17450 t20625)
(.stop 47 t17451 t20625))
(.left true 942089843750000000000000000
(.stop 127 t17452 t20625)
(.stop 47 t17453 t20625))))
(.left false 687500000000000000000000000
(.stop 47 t17454 t20692)
(.stop 47 t17455 t20692)))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t17450 t20628)
(.stop 47 t17451 t20628))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17452 t20631)
(.stop 95 t17452 t20630))
(.stop 63 t17453 t20628)))
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.stop 63 t17450 t20633)
(.stop 95 t17450 t20632))
(.stop 63 t17451 t20629))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17452 t20633)
(.stop 127 t17452 t20632))
(.stop 63 t17453 t20629))))
(.right false 514500000000000000000000000
(.stop 63 t18040 t20628)
(.stop 95 t18040 t20629)))))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.stop 63 t17458 t20624)
(.right false 85750000000000000000000000
(.left true 310859375000000000000000000
(.stop 63 t17459 t20700)
(.stop 95 t17460 t20700))
(.left true 310859375000000000000000000
(.stop 95 t17459 t20701)
(.stop 95 t17460 t20701))))
(.left true 215937500000000000000000000
(.stop 63 t17463 t20624)
(.right false 85750000000000000000000000
(.stop 127 t20718 t20700)
(.left true 310859375000000000000000000
(.stop 95 t17464 t20701)
(.stop 95 t17465 t20701)))))
(.right false 257250000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t17458 t20626)
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t17459 t20703)
(.stop 95 t17460 t20703))
(.left true 310859375000000000000000000
(.stop 95 t17459 t20702)
(.stop 127 t17460 t20702))))
(.left true 215937500000000000000000000
(.stop 95 t17463 t20626)
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t17464 t20703)
(.stop 127 t17465 t20703))
(.left true 310859375000000000000000000
(.stop 95 t17464 t20702)
(.stop 127 t17465 t20702)))))
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t17458 t20627)
(.right true 105000000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t17459 t20635)
(.stop 127 t17460 t20635))
(.left true 310859375000000000000000000
(.stop 95 t17459 t20634)
(.stop 127 t17460 t20634))))
(.right true 105000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t17463 t20635)
(.left true 310859375000000000000000000
(.stop 95 t17464 t20635)
(.stop 159 t17465 t20635)))
(.left true 215937500000000000000000000
(.stop 95 t17463 t20634)
(.left true 310859375000000000000000000
(.stop 95 t17464 t20634)
(.stop 127 t17465 t20634)))))))
(.right false 514500000000000000000000000
(.right true 105000000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t17458 t20631)
(.right true 61250000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t17459 t20705)
(.stop 95 t17460 t20705))
(.left true 310859375000000000000000000
(.stop 95 t17459 t20704)
(.stop 191 t17460 t20704))))
(.left true 215937500000000000000000000
(.stop 95 t17463 t20631)
(.right true 61250000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t17464 t20705)
(.stop 95 t17465 t20705))
(.left true 310859375000000000000000000
(.stop 95 t17464 t20704)
(.stop 159 t17465 t20704)))))
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t17468 t20636)
(.stop 127 t17468 t20637))
(.left false 875000000000000000000000000
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.stop 95 t17459 t20636)
(.stop 95 t17459 t20637))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t17469 t20636)
(.stop 127 t17470 t20636))
(.right true 131250000000000000000000000
(.stop 127 t17460 t20720)
(.stop 159 t17460 t20719))))
(.right false 428750000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t17464 t20636)
(.right true 131250000000000000000000000
(.stop 127 t17465 t20722)
(.stop 127 t17465 t20721)))
(.left true 310859375000000000000000000
(.stop 95 t17464 t20637)
(.right true 131250000000000000000000000
(.stop 127 t17465 t20720)
(.stop 127 t17465 t20719)))))))
(.right true 105000000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.stop 95 t17458 t20633)
(.right true 61250000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t17459 t20707)
(.stop 95 t17460 t20707))
(.left true 310859375000000000000000000
(.stop 95 t17459 t20706)
(.stop 127 t17460 t20706))))
(.left true 215937500000000000000000000
(.stop 95 t17463 t20633)
(.right true 61250000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t17464 t20707)
(.stop 95 t17465 t20707))
(.left true 310859375000000000000000000
(.stop 95 t17464 t20706)
(.stop 127 t17465 t20706)))))
(.left true 215937500000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t17468 t20639)
(.stop 127 t17468 t20638))
(.left false 875000000000000000000000000
(.left true 310859375000000000000000000
(.right true 131250000000000000000000000
(.stop 95 t17459 t20639)
(.stop 127 t17459 t20638))
(.right true 131250000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t17469 t20639)
(.stop 127 t17470 t20639))
(.left true 372558593750000000000000000
(.stop 127 t17469 t20638)
(.stop 159 t17470 t20638))))
(.left true 310859375000000000000000000
(.stop 127 t17464 t20632)
(.right true 131250000000000000000000000
(.stop 159 t17465 t20639)
(.left true 372558593750000000000000000
(.stop 127 t17471 t20638)
(.stop 127 t17472 t20638)))))))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 875000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t20723 t20700)
(.stop 95 t20724 t20700))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17473 t20701)
(.stop 95 t17480 t20701))
(.left true 524433593750000000000000000
(.stop 95 t17476 t20701)
(.stop 95 t17477 t20701))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t18105 t20700)
(.stop 95 t18105 t20701))
(.stop 95 t18106 t20624))
(.left true 714277343750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t18107 t20700)
(.stop 95 t18107 t20701))
(.right false 85750000000000000000000000
(.stop 95 t18111 t20700)
(.stop 95 t18111 t20701)))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17473 t20703)
(.stop 95 t17480 t20703))
(.left true 524433593750000000000000000
(.stop 95 t17476 t20703)
(.stop 95 t17477 t20703)))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17473 t20702)
(.stop 95 t17480 t20702))
(.left true 524433593750000000000000000
(.stop 95 t17476 t20702)
(.stop 95 t17477 t20702))))
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17473 t20635)
(.stop 95 t17480 t20635))
(.left true 524433593750000000000000000
(.stop 95 t17476 t20635)
(.stop 127 t17477 t20635)))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17473 t20634)
(.stop 127 t17480 t20634))
(.left true 524433593750000000000000000
(.stop 95 t17476 t20634)
(.stop 127 t17477 t20634)))))
(.right false 257250000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.stop 159 t18105 t20626)
(.stop 95 t18106 t20626))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t18107 t20703)
(.stop 95 t18107 t20702))
(.right true 105000000000000000000000000
(.stop 95 t18111 t20703)
(.stop 95 t18111 t20702))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t18105 t20635)
(.stop 95 t18105 t20634))
(.right true 105000000000000000000000000
(.stop 95 t18106 t20635)
(.stop 95 t18106 t20634)))
(.right true 105000000000000000000000000
(.left true 714277343750000000000000000
(.stop 127 t18107 t20635)
(.stop 95 t18111 t20635))
(.left true 714277343750000000000000000
(.stop 127 t18107 t20634)
(.stop 127 t18111 t20634)))))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 937500000000000000000000000
(.stop 127 t20725 t20700)
(.stop 127 t20726 t20700))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17517 t20701)
(.stop 95 t17518 t20701))
(.left true 524433593750000000000000000
(.stop 95 t17521 t20701)
(.stop 127 t17524 t20701))))
(.left false 937500000000000000000000000
(.right false 85750000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t18134 t20700)
(.stop 95 t18139 t20700))
(.left true 714277343750000000000000000
(.stop 127 t18134 t20701)
(.stop 127 t18139 t20701)))
(.right false 85750000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t18137 t20700)
(.stop 95 t18140 t20700))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t18137 t20728)
(.stop 95 t18137 t20727))
(.right true 105000000000000000000000000
(.stop 95 t18140 t20728)
(.stop 95 t18140 t20727))))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17517 t20703)
(.stop 127 t17518 t20703))
(.left true 524433593750000000000000000
(.stop 95 t17521 t20703)
(.stop 127 t17524 t20703)))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17517 t20702)
(.stop 127 t17518 t20702))
(.left true 524433593750000000000000000
(.stop 95 t17521 t20702)
(.stop 127 t17524 t20702))))
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17517 t20635)
(.stop 127 t17518 t20635))
(.right true 61250000000000000000000000
(.stop 127 t20726 t20730)
(.stop 159 t20726 t20729)))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17517 t20634)
(.stop 127 t17518 t20634))
(.left true 524433593750000000000000000
(.stop 95 t17521 t20634)
(.stop 127 t17524 t20634)))))
(.right false 257250000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 127 t18134 t20703)
(.stop 127 t18134 t20702))
(.right true 105000000000000000000000000
(.stop 127 t18139 t20703)
(.stop 127 t18139 t20702)))
(.left true 714277343750000000000000000
(.right true 105000000000000000000000000
(.stop 255 t18137 t20703)
(.stop 127 t18137 t20702))
(.right true 105000000000000000000000000
(.stop 159 t18140 t20703)
(.stop 127 t18140 t20702))))
(.left false 937500000000000000000000000
(.right true 105000000000000000000000000
(.left true 714277343750000000000000000
(.stop 191 t18134 t20635)
(.stop 127 t18139 t20635))
(.left true 714277343750000000000000000
(.stop 127 t18134 t20634)
(.stop 127 t18139 t20634)))
(.right true 105000000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t18137 t20730)
(.stop 127 t18137 t20729))
(.right true 61250000000000000000000000
(.stop 95 t18140 t20730)
(.stop 127 t18140 t20729)))
(.left true 714277343750000000000000000
(.stop 159 t18137 t20634)
(.stop 127 t18140 t20634))))))))
(.left false 875000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.stop 63 t17650 t20624)
(.stop 47 t17651 t20624))
(.left true 942089843750000000000000000
(.stop 95 t18141 t20624)
(.stop 63 t17656 t20624)))
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right false 257250000000000000000000000
(.stop 63 t17650 t20626)
(.stop 95 t17650 t20627))
(.stop 63 t17651 t20625))
(.right false 257250000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t18141 t20626)
(.stop 63 t17656 t20626))
(.left true 942089843750000000000000000
(.stop 95 t18141 t20627)
(.stop 63 t17656 t20627)))))
(.right false 171500000000000000000000000
(.stop 127 t20731 t20624)
(.left false 812500000000000000000000000
(.stop 47 t17663 t20625)
(.stop 63 t17664 t20625))))
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.stop 191 t18142 t20624)
(.stop 63 t17675 t20624))
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t18145 t20700)
(.stop 95 t18145 t20701))
(.stop 95 t17680 t20624)))
(.left false 937500000000000000000000000
(.right false 257250000000000000000000000
(.left true 942089843750000000000000000
(.stop 127 t18142 t20626)
(.stop 63 t17675 t20626))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t18142 t20635)
(.stop 95 t18142 t20634))
(.stop 95 t17675 t20627)))
(.right false 257250000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t18145 t20703)
(.stop 95 t18145 t20702))
(.stop 95 t17680 t20626))
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.stop 127 t18145 t20635)
(.stop 127 t18145 t20634))
(.stop 95 t17680 t20627)))))
(.left false 937500000000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t17685 t20624)
(.stop 63 t17685 t20625))
(.right false 171500000000000000000000000
(.stop 63 t20732 t20624)
(.left true 1207871093750000000000000000
(.stop 63 t17688 t20625)
(.stop 47 t17689 t20625)))))))
(.left true 823437500000000000000000000
(.left false 875000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17473 t20705)
(.stop 95 t17480 t20705))
(.left true 524433593750000000000000000
(.stop 95 t17476 t20705)
(.stop 95 t17477 t20705)))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t17473 t20704)
(.stop 127 t17480 t20704))
(.right false 428750000000000000000000000
(.stop 159 t20724 t20733)
(.stop 159 t20724 t20734))))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.left false 812500000000000000000000000
(.stop 127 t17473 t20636)
(.stop 127 t17476 t20636))
(.left false 812500000000000000000000000
(.stop 127 t17480 t20636)
(.stop 127 t17477 t20636)))
(.left true 524433593750000000000000000
(.left false 812500000000000000000000000
(.stop 127 t17473 t20637)
(.stop 127 t17476 t20637))
(.left false 812500000000000000000000000
(.stop 159 t17480 t20637)
(.stop 159 t17477 t20637)))))
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t18105 t20705)
(.stop 127 t18105 t20704))
(.right true 61250000000000000000000000
(.stop 95 t18106 t20705)
(.stop 127 t18106 t20704)))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t18107 t20705)
(.right false 428750000000000000000000000
(.stop 95 t18107 t20733)
(.stop 127 t18107 t20734)))
(.right true 61250000000000000000000000
(.stop 95 t18111 t20705)
(.stop 159 t18111 t20704))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.stop 127 t18105 t20636)
(.stop 159 t18105 t20637))
(.right false 428750000000000000000000000
(.stop 95 t18106 t20636)
(.stop 127 t18106 t20637)))
(.right false 428750000000000000000000000
(.left true 714277343750000000000000000
(.stop 159 t18107 t20636)
(.stop 127 t18111 t20636))
(.left true 714277343750000000000000000
(.stop 191 t18107 t20637)
(.stop 159 t18111 t20637))))))
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t20723 t20707)
(.left true 524433593750000000000000000
(.stop 95 t17476 t20707)
(.stop 95 t17477 t20707)))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17473 t20706)
(.stop 127 t17480 t20706))
(.left true 524433593750000000000000000
(.stop 127 t17476 t20706)
(.stop 127 t17477 t20706))))
(.left true 524433593750000000000000000
(.right true 131250000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t17473 t20639)
(.stop 127 t17476 t20639))
(.left false 812500000000000000000000000
(.stop 159 t17473 t20638)
(.stop 159 t17476 t20638)))
(.left false 812500000000000000000000000
(.right true 131250000000000000000000000
(.stop 191 t17480 t20639)
(.right false 600250000000000000000000000
(.stop 159 t17480 t20735)
(.stop 159 t17480 t20713)))
(.right true 131250000000000000000000000
(.stop 191 t17477 t20639)
(.right false 600250000000000000000000000
(.stop 159 t17477 t20735)
(.stop 159 t17477 t20713))))))
(.right true 105000000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t18105 t20707)
(.stop 127 t18105 t20706))
(.right true 61250000000000000000000000
(.stop 95 t18106 t20707)
(.stop 127 t18106 t20706)))
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t18107 t20707)
(.stop 127 t18107 t20706))
(.right true 61250000000000000000000000
(.stop 95 t18111 t20707)
(.stop 127 t18111 t20706))))
(.left true 714277343750000000000000000
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.right true 131250000000000000000000000
(.stop 127 t18105 t20736)
(.stop 159 t18105 t20735))
(.right true 131250000000000000000000000
(.stop 159 t18105 t20714)
(.stop 159 t18105 t20713)))
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.stop 159 t18107 t20736)
(.stop 159 t18107 t20714))
(.right false 600250000000000000000000000
(.stop 159 t18107 t20735)
(.stop 191 t18107 t20713))))
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.stop 159 t18106 t20711)
(.stop 191 t18106 t20712))
(.right false 600250000000000000000000000
(.stop 159 t18111 t20711)
(.right true 131250000000000000000000000
(.stop 127 t18111 t20714)
(.stop 159 t18111 t20713))))))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17517 t20705)
(.stop 95 t17518 t20705))
(.left true 524433593750000000000000000
(.stop 95 t17521 t20705)
(.stop 127 t17524 t20705)))
(.left false 937500000000000000000000000
(.right false 428750000000000000000000000
(.stop 159 t20725 t20733)
(.stop 159 t20725 t20734))
(.right false 428750000000000000000000000
(.stop 159 t20726 t20733)
(.stop 159 t20726 t20734))))
(.right false 428750000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t17517 t20636)
(.stop 159 t17518 t20636))
(.left true 524433593750000000000000000
(.stop 127 t17521 t20636)
(.stop 127 t17524 t20636)))
(.left true 524433593750000000000000000
(.right true 131250000000000000000000000
(.stop 127 t18148 t20720)
(.stop 127 t18148 t20719))
(.left false 937500000000000000000000000
(.stop 159 t17518 t20637)
(.stop 159 t17524 t20637)))))
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 61250000000000000000000000
(.stop 127 t18134 t20705)
(.right false 428750000000000000000000000
(.stop 127 t18134 t20733)
(.stop 127 t18134 t20734)))
(.right true 61250000000000000000000000
(.stop 127 t18139 t20705)
(.right false 428750000000000000000000000
(.stop 95 t18139 t20733)
(.stop 127 t18139 t20734))))
(.right true 61250000000000000000000000
(.left true 714277343750000000000000000
(.stop 159 t18137 t20705)
(.stop 127 t18140 t20705))
(.left true 714277343750000000000000000
(.right false 428750000000000000000000000
(.stop 127 t18137 t20733)
(.stop 127 t18137 t20734))
(.right false 428750000000000000000000000
(.stop 127 t18140 t20733)
(.stop 127 t18140 t20734)))))
(.right false 428750000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.stop 159 t18134 t20636)
(.stop 127 t18139 t20636))
(.left true 714277343750000000000000000
(.right true 131250000000000000000000000
(.stop 127 t18137 t20722)
(.stop 127 t18137 t20721))
(.stop 159 t18140 t20636)))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 131250000000000000000000000
(.stop 127 t18134 t20720)
(.stop 159 t18134 t20719))
(.stop 159 t18139 t20637))
(.left true 714277343750000000000000000
(.right true 131250000000000000000000000
(.stop 159 t18137 t20720)
(.stop 159 t18137 t20719))
(.right true 131250000000000000000000000
(.stop 127 t18140 t20720)
(.stop 127 t18140 t20719)))))))
(.left true 614609375000000000000000000
(.right true 105000000000000000000000000
(.right true 61250000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17517 t20707)
(.stop 95 t17518 t20707))
(.left true 524433593750000000000000000
(.stop 95 t17521 t20707)
(.stop 127 t17524 t20707)))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t17517 t20706)
(.stop 127 t17518 t20706))
(.left true 524433593750000000000000000
(.stop 127 t17521 t20706)
(.stop 127 t17524 t20706))))
(.left true 524433593750000000000000000
(.right true 131250000000000000000000000
(.stop 255 t18148 t20639)
(.left false 937500000000000000000000000
(.stop 127 t17517 t20638)
(.stop 127 t17521 t20638)))
(.right true 131250000000000000000000000
(.left false 937500000000000000000000000
(.stop 191 t17518 t20639)
(.stop 159 t17524 t20639))
(.left false 937500000000000000000000000
(.right false 600250000000000000000000000
(.stop 127 t17518 t20735)
(.stop 159 t17518 t20713))
(.stop 191 t17524 t20638)))))
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.right true 61250000000000000000000000
(.left true 714277343750000000000000000
(.stop 127 t18134 t20707)
(.stop 127 t18139 t20707))
(.left true 714277343750000000000000000
(.stop 159 t18134 t20706)
(.stop 127 t18139 t20706)))
(.right true 61250000000000000000000000
(.left true 714277343750000000000000000
(.stop 127 t18137 t20707)
(.stop 127 t18140 t20707))
(.left true 714277343750000000000000000
(.stop 159 t18137 t20706)
(.stop 159 t18140 t20706))))
(.left true 714277343750000000000000000
(.left false 937500000000000000000000000
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.stop 159 t18134 t20736)
(.stop 159 t18134 t20714))
(.right false 600250000000000000000000000
(.stop 159 t18134 t20735)
(.stop 191 t18134 t20713)))
(.right true 131250000000000000000000000
(.right false 600250000000000000000000000
(.stop 159 t18137 t20736)
(.stop 159 t18137 t20714))
(.right false 600250000000000000000000000
(.stop 159 t18137 t20735)
(.stop 159 t18137 t20713))))
(.left false 937500000000000000000000000
(.right true 131250000000000000000000000
(.stop 255 t18139 t20639)
(.right false 600250000000000000000000000
(.stop 159 t18139 t20735)
(.stop 159 t18139 t20713)))
(.right true 131250000000000000000000000
(.stop 255 t18140 t20639)
(.right false 600250000000000000000000000
(.stop 159 t18140 t20735)
(.stop 159 t18140 t20713)))))))))
(.left false 875000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17650 t20631)
(.stop 159 t17650 t20630))
(.stop 63 t17651 t20628))
(.right true 105000000000000000000000000
(.left true 942089843750000000000000000
(.stop 159 t18141 t20631)
(.stop 63 t17656 t20631))
(.left true 942089843750000000000000000
(.right false 428750000000000000000000000
(.stop 95 t18141 t20636)
(.stop 95 t18141 t20637))
(.stop 95 t17656 t20630))))
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right true 105000000000000000000000000
(.stop 95 t17650 t20633)
(.stop 159 t17650 t20632))
(.stop 95 t17651 t20629))
(.right true 105000000000000000000000000
(.left true 942089843750000000000000000
(.stop 127 t18141 t20633)
(.stop 63 t17656 t20633))
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.stop 127 t18141 t20711)
(.stop 127 t18141 t20712))
(.stop 95 t17656 t20632)))))
(.right false 514500000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t17663 t20628)
(.stop 63 t17664 t20628))
(.left false 812500000000000000000000000
(.stop 63 t17663 t20629)
(.stop 63 t17664 t20629))))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 937500000000000000000000000
(.right true 105000000000000000000000000
(.left true 942089843750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t18142 t20705)
(.stop 127 t18142 t20704))
(.stop 95 t17675 t20631))
(.left true 942089843750000000000000000
(.right false 428750000000000000000000000
(.stop 95 t18142 t20636)
(.stop 127 t18142 t20637))
(.stop 95 t17675 t20630)))
(.right true 105000000000000000000000000
(.left true 942089843750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t18145 t20705)
(.stop 159 t18145 t20704))
(.stop 95 t17680 t20631))
(.left true 942089843750000000000000000
(.right false 428750000000000000000000000
(.stop 127 t18145 t20636)
(.stop 127 t18145 t20637))
(.stop 127 t17680 t20630))))
(.right true 105000000000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t18142 t20707)
(.stop 127 t18142 t20706))
(.stop 95 t17675 t20633))
(.left true 942089843750000000000000000
(.right true 61250000000000000000000000
(.stop 95 t18145 t20707)
(.stop 127 t18145 t20706))
(.stop 95 t17680 t20633)))
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.stop 127 t18142 t20711)
(.stop 159 t18142 t20712))
(.stop 95 t17675 t20632))
(.left true 942089843750000000000000000
(.right true 131250000000000000000000000
(.stop 159 t18145 t20639)
(.stop 255 t18145 t20638))
(.stop 127 t17680 t20632)))))
(.right false 514500000000000000000000000
(.left false 937500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 63 t17686 t20628)
(.stop 47 t17687 t20628))
(.left true 1207871093750000000000000000
(.stop 95 t17688 t20628)
(.stop 47 t17689 t20628)))
(.left false 937500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 63 t17686 t20629)
(.stop 47 t17687 t20629))
(.left true 1207871093750000000000000000
(.stop 95 t17688 t20629)
(.stop 47 t17689 t20629))))))))))
(.left false 750000000000000000000000000
(.left true 2873750000000000000000000000
(.left true 2038437500000000000000000000
(.left false 625000000000000000000000000
(.right false 343000000000000000000000000
(.stop 47 t17699 t20692)
(.left true 1677734375000000000000000000
(.stop 31 t17700 t20694)
(.stop 23 t17701 t20694)))
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 31 t17702 t20692)
(.stop 23 t17703 t20692))
(.left true 1677734375000000000000000000
(.stop 47 t17702 t20694)
(.stop 23 t17703 t20694))))
(.left false 625000000000000000000000000
(.stop 23 t17704 t20698)
(.stop 23 t17705 t20698)))
(.left true 3860937500000000000000000000
(.left false 625000000000000000000000000
(.stop 15 t17706 t20698)
(.stop 15 t17707 t20698))
(.left false 625000000000000000000000000
(.stop 15 t17708 t20698)
(.stop 15 t17709 t20698))))
(.left true 2873750000000000000000000000
(.left true 2038437500000000000000000000
(.left false 875000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 47 t17710 t20692)
(.stop 31 t17711 t20692))
(.left true 1677734375000000000000000000
(.stop 47 t17710 t20694)
(.stop 31 t17711 t20694)))
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t17714 t20692)
(.stop 47 t17715 t20692))
(.stop 31 t17716 t20692))
(.left true 1677734375000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t17714 t20694)
(.stop 47 t17715 t20694))
(.stop 31 t17716 t20694))))
(.left false 875000000000000000000000000
(.stop 47 t20737 t20698)
(.left true 2437109375000000000000000000
(.stop 23 t17719 t20698)
(.stop 23 t17720 t20698))))
(.left false 875000000000000000000000000
(.left true 3860937500000000000000000000
(.stop 23 t17721 t20698)
(.stop 15 t17722 t20698))
(.left true 3860937500000000000000000000
(.left true 3348359375000000000000000000
(.stop 15 t17723 t20698)
(.stop 15 t17724 t20698))
(.left true 4411484375000000000000000000
(.stop 11 t17725 t20698)
(.stop 11 t17726 t20698))))))))

theorem tree01_ok : Route.test 92 359 61251772749119 tree01 x0 y1 = true := by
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
(.right false 85750000000000000000000000
(.stop 63 t17228 t20640)
(.stop 95 t17228 t20641))
(.left true 310859375000000000000000000
(.stop 95 t17234 t20738)
(.stop 63 t17235 t20738)))
(.left true 215937500000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t17230 t20640)
(.left false 187500000000000000000000000
(.stop 95 t17728 t20641)
(.stop 95 t17729 t20641)))
(.left true 310859375000000000000000000
(.right false 85750000000000000000000000
(.stop 63 t17232 t20640)
(.left false 187500000000000000000000000
(.stop 63 t17236 t20641)
(.stop 95 t17237 t20641)))
(.right false 85750000000000000000000000
(.stop 63 t17233 t20640)
(.stop 63 t17233 t20641)))))
(.left false 125000000000000000000000000
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17228 t20645)
(.stop 95 t17228 t20739))
(.left false 62500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17730 t20648)
(.stop 95 t17730 t20649))
(.right true 163750000000000000000000000
(.stop 63 t17732 t20648)
(.stop 127 t17732 t20649))))
(.right false 257250000000000000000000000
(.left true 310859375000000000000000000
(.stop 95 t17234 t20644)
(.stop 63 t17235 t20644))
(.left true 310859375000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t17733 t20740)
(.stop 127 t17734 t20740))
(.stop 95 t17235 t20740))))
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17728 t20645)
(.stop 95 t17728 t20739))
(.right true 163750000000000000000000000
(.stop 63 t17729 t20645)
(.right false 214375000000000000000000000
(.stop 95 t17729 t20646)
(.stop 95 t17729 t20647))))
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17728 t20648)
(.right false 300125000000000000000000000
(.stop 95 t17728 t20650)
(.stop 127 t17728 t20651)))
(.right true 163750000000000000000000000
(.stop 63 t17729 t20648)
(.right false 300125000000000000000000000
(.stop 127 t17729 t20650)
(.left true 158984375000000000000000000
(.stop 127 t17752 t20651)
(.stop 159 t17753 t20651))))))
(.right false 257250000000000000000000000
(.left true 310859375000000000000000000
(.left false 187500000000000000000000000
(.stop 95 t17236 t20644)
(.right true 163750000000000000000000000
(.stop 63 t17237 t20645)
(.stop 95 t17237 t20739)))
(.left false 187500000000000000000000000
(.stop 63 t17238 t20644)
(.stop 95 t17239 t20644)))
(.left true 310859375000000000000000000
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17236 t20648)
(.left true 258652343750000000000000000
(.stop 95 t17756 t20649)
(.stop 95 t17757 t20649)))
(.right true 163750000000000000000000000
(.stop 63 t17237 t20648)
(.left true 258652343750000000000000000
(.right false 300125000000000000000000000
(.stop 95 t17736 t20650)
(.stop 95 t17736 t20651))
(.stop 127 t17737 t20649))))
(.left false 187500000000000000000000000
(.stop 95 t17238 t20740)
(.left true 372558593750000000000000000
(.stop 95 t17738 t20740)
(.stop 63 t17739 t20740))))))))
(.right false 514500000000000000000000000
(.left false 125000000000000000000000000
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.left false 62500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17730 t20663)
(.stop 127 t17730 t20664))
(.right true 163750000000000000000000000
(.stop 63 t17732 t20663)
(.left true 158984375000000000000000000
(.stop 127 t17740 t20664)
(.right false 385875000000000000000000000
(.stop 95 t17741 t20741)
(.stop 127 t17741 t20742)))))
(.left false 62500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17730 t20666)
(.left true 158984375000000000000000000
(.stop 95 t17768 t20667)
(.stop 127 t17769 t20667)))
(.right true 163750000000000000000000000
(.stop 63 t17732 t20666)
(.left true 158984375000000000000000000
(.stop 127 t17740 t20667)
(.right true 193437500000000000000000000
(.stop 95 t17741 t20670)
(.stop 127 t17741 t20671))))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.left false 62500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17733 t20663)
(.stop 95 t17733 t20664))
(.right true 163750000000000000000000000
(.stop 63 t17734 t20663)
(.left true 258652343750000000000000000
(.stop 95 t17742 t20664)
(.stop 95 t17743 t20664))))
(.left false 62500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17733 t20666)
(.left true 258652343750000000000000000
(.stop 95 t17770 t20667)
(.stop 95 t17771 t20667)))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17742 t20666)
(.stop 127 t17742 t20667))
(.right true 163750000000000000000000000
(.stop 63 t17743 t20666)
(.stop 95 t17743 t20667)))))
(.right false 428750000000000000000000000
(.left false 62500000000000000000000000
(.stop 95 t17744 t20743)
(.stop 95 t17745 t20743))
(.left false 62500000000000000000000000
(.stop 95 t17744 t20665)
(.left true 372558593750000000000000000
(.stop 95 t17746 t20665)
(.stop 63 t17747 t20665))))))
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17728 t20663)
(.left true 158984375000000000000000000
(.stop 159 t17748 t20664)
(.right false 385875000000000000000000000
(.stop 127 t17749 t20741)
(.right true 193437500000000000000000000
(.stop 95 t17749 t20744)
(.stop 127 t17749 t20673)))))
(.right true 163750000000000000000000000
(.stop 95 t17729 t20663)
(.left true 158984375000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17752 t20668)
(.stop 127 t17752 t20669))
(.right true 193437500000000000000000000
(.stop 95 t17753 t20668)
(.right false 385875000000000000000000000
(.stop 127 t17753 t20672)
(.stop 159 t17753 t20673))))))
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17728 t20666)
(.left true 158984375000000000000000000
(.stop 159 t17748 t20667)
(.left false 156250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17754 t20670)
(.stop 127 t17754 t20671))
(.right true 193437500000000000000000000
(.stop 95 t17755 t20670)
(.stop 127 t17755 t20671)))))
(.right true 163750000000000000000000000
(.stop 95 t17729 t20666)
(.left true 158984375000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17752 t20670)
(.stop 127 t17752 t20671))
(.right true 193437500000000000000000000
(.stop 95 t17753 t20670)
(.left false 218750000000000000000000000
(.stop 159 t17776 t20671)
(.stop 191 t17777 t20671)))))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.left false 187500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17236 t20663)
(.left true 258652343750000000000000000
(.right false 385875000000000000000000000
(.stop 95 t17756 t20741)
(.stop 95 t17756 t20742))
(.stop 127 t17757 t20664)))
(.right true 163750000000000000000000000
(.stop 63 t17237 t20663)
(.left true 258652343750000000000000000
(.right false 385875000000000000000000000
(.stop 127 t17736 t20741)
(.right true 193437500000000000000000000
(.stop 95 t17736 t20744)
(.stop 127 t17736 t20673)))
(.right false 385875000000000000000000000
(.stop 127 t17737 t20741)
(.stop 159 t17737 t20742)))))
(.left false 187500000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17756 t20666)
(.right true 193437500000000000000000000
(.stop 95 t17756 t20670)
(.left false 156250000000000000000000000
(.stop 95 t17758 t20671)
(.stop 127 t17759 t20671))))
(.right true 163750000000000000000000000
(.stop 63 t17757 t20666)
(.left false 156250000000000000000000000
(.stop 127 t17778 t20667)
(.stop 159 t17779 t20667))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17736 t20666)
(.right true 193437500000000000000000000
(.stop 95 t17736 t20670)
(.left false 218750000000000000000000000
(.stop 127 t17760 t20671)
(.stop 159 t17761 t20671))))
(.right true 163750000000000000000000000
(.stop 63 t17737 t20666)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 63 t17762 t20670)
(.stop 127 t17762 t20671))
(.right true 193437500000000000000000000
(.stop 95 t17763 t20670)
(.right false 471625000000000000000000000
(.stop 95 t17763 t20689)
(.stop 127 t17763 t20690))))))))
(.right false 428750000000000000000000000
(.left false 187500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t17764 t20743)
(.stop 63 t17765 t20743))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17738 t20663)
(.right false 385875000000000000000000000
(.stop 95 t17738 t20741)
(.stop 95 t17738 t20742)))
(.stop 95 t17739 t20743)))
(.left false 187500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17764 t20666)
(.left false 156250000000000000000000000
(.stop 95 t17786 t20667)
(.stop 95 t17787 t20667)))
(.stop 95 t17765 t20665))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17738 t20666)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 63 t17766 t20670)
(.stop 95 t17766 t20671))
(.right true 193437500000000000000000000
(.stop 63 t17767 t20670)
(.stop 159 t17767 t20671))))
(.right true 163750000000000000000000000
(.stop 63 t17739 t20666)
(.left false 218750000000000000000000000
(.stop 95 t17791 t20667)
(.stop 95 t17792 t20667)))))))))
(.left false 125000000000000000000000000
(.left true 215937500000000000000000000
(.left false 62500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17730 t20677)
(.left true 158984375000000000000000000
(.stop 95 t17768 t20678)
(.stop 127 t17769 t20678)))
(.left true 158984375000000000000000000
(.stop 127 t17768 t20676)
(.right true 163750000000000000000000000
(.stop 63 t17769 t20681)
(.stop 127 t17769 t20682))))
(.right false 600250000000000000000000000
(.left true 158984375000000000000000000
(.stop 127 t17740 t20675)
(.right true 163750000000000000000000000
(.stop 63 t17741 t20677)
(.left false 93750000000000000000000000
(.stop 127 t20745 t20678)
(.stop 159 t20746 t20678))))
(.left true 158984375000000000000000000
(.stop 127 t17740 t20676)
(.right true 163750000000000000000000000
(.stop 63 t17741 t20681)
(.left false 93750000000000000000000000
(.stop 127 t20745 t20682)
(.stop 127 t20746 t20682))))))
(.left true 310859375000000000000000000
(.right false 600250000000000000000000000
(.left false 62500000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17770 t20677)
(.stop 95 t17770 t20678))
(.stop 127 t17771 t20675))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17742 t20677)
(.right true 193437500000000000000000000
(.stop 63 t17742 t20679)
(.stop 127 t17742 t20680)))
(.right true 163750000000000000000000000
(.stop 63 t17743 t20677)
(.left false 93750000000000000000000000
(.stop 95 t17772 t20678)
(.stop 95 t17773 t20678)))))
(.left false 62500000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17770 t20681)
(.stop 95 t17770 t20682))
(.right true 163750000000000000000000000
(.stop 63 t17771 t20681)
(.stop 95 t17771 t20682)))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17742 t20681)
(.left false 93750000000000000000000000
(.stop 95 t20747 t20682)
(.stop 127 t20748 t20682)))
(.right true 163750000000000000000000000
(.stop 63 t17743 t20681)
(.left false 93750000000000000000000000
(.stop 95 t17772 t20682)
(.stop 127 t17773 t20682))))))
(.left false 62500000000000000000000000
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t17774 t20675)
(.stop 63 t17775 t20675))
(.left true 372558593750000000000000000
(.stop 95 t17774 t20676)
(.stop 95 t17775 t20676)))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17746 t20677)
(.left false 93750000000000000000000000
(.stop 95 t20749 t20678)
(.stop 95 t20750 t20678)))
(.stop 95 t17747 t20675))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17746 t20681)
(.left false 93750000000000000000000000
(.stop 95 t20749 t20682)
(.stop 127 t20750 t20682)))
(.right true 163750000000000000000000000
(.stop 63 t17747 t20681)
(.stop 95 t17747 t20682)))))))
(.left true 215937500000000000000000000
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.left true 158984375000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17748 t20677)
(.stop 127 t17748 t20678))
(.right true 163750000000000000000000000
(.stop 63 t17749 t20677)
(.left false 156250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17754 t20679)
(.stop 127 t17754 t20680))
(.right true 193437500000000000000000000
(.stop 95 t17755 t20679)
(.stop 159 t17755 t20680)))))
(.left true 158984375000000000000000000
(.stop 159 t17748 t20676)
(.left false 156250000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17754 t20681)
(.stop 159 t17754 t20682))
(.right true 163750000000000000000000000
(.stop 63 t17755 t20681)
(.stop 255 t17755 t20682)))))
(.right false 600250000000000000000000000
(.left true 158984375000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17752 t20677)
(.stop 159 t17752 t20678))
(.right true 163750000000000000000000000
(.stop 95 t17753 t20677)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17776 t20679)
(.stop 159 t17776 t20680))
(.right true 193437500000000000000000000
(.stop 95 t17777 t20679)
(.stop 191 t17777 t20680)))))
(.left true 158984375000000000000000000
(.stop 159 t17752 t20676)
(.right true 163750000000000000000000000
(.stop 95 t17753 t20681)
(.left false 218750000000000000000000000
(.left true 182714843750000000000000000
(.stop 127 t20751 t20682)
(.stop 127 t20752 t20682))
(.left true 182714843750000000000000000
(.stop 127 t20753 t20682)
(.stop 159 t20754 t20682)))))))
(.left true 310859375000000000000000000
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17756 t20677)
(.left false 156250000000000000000000000
(.stop 159 t17758 t20678)
(.right true 193437500000000000000000000
(.stop 95 t17759 t20679)
(.stop 127 t17759 t20680))))
(.right true 163750000000000000000000000
(.stop 63 t17757 t20677)
(.left false 156250000000000000000000000
(.right true 193437500000000000000000000
(.stop 63 t17778 t20679)
(.stop 95 t17778 t20680))
(.right true 193437500000000000000000000
(.stop 63 t17779 t20679)
(.stop 159 t17779 t20680)))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17756 t20681)
(.left false 156250000000000000000000000
(.stop 127 t17758 t20682)
(.right true 193437500000000000000000000
(.stop 95 t17759 t20755)
(.stop 127 t17759 t20756))))
(.right true 163750000000000000000000000
(.stop 63 t17757 t20681)
(.left false 156250000000000000000000000
(.right true 193437500000000000000000000
(.stop 63 t17778 t20755)
(.stop 127 t17778 t20756))
(.right true 193437500000000000000000000
(.stop 95 t17779 t20755)
(.right false 643125000000000000000000000
(.stop 127 t17779 t20757)
(.stop 127 t17779 t20758)))))))
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17736 t20677)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17760 t20679)
(.stop 127 t17760 t20680))
(.right true 193437500000000000000000000
(.stop 95 t17761 t20679)
(.stop 159 t17761 t20680))))
(.right true 163750000000000000000000000
(.stop 63 t17737 t20677)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17762 t20679)
(.right false 557375000000000000000000000
(.stop 127 t17762 t20759)
(.stop 127 t17762 t20760)))
(.right true 193437500000000000000000000
(.stop 95 t17763 t20679)
(.right false 557375000000000000000000000
(.stop 127 t17763 t20759)
(.stop 191 t17763 t20760))))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17736 t20681)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17760 t20755)
(.stop 127 t17760 t20756))
(.right true 193437500000000000000000000
(.stop 95 t17761 t20755)
(.stop 159 t17761 t20756))))
(.right true 163750000000000000000000000
(.stop 63 t17737 t20681)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17762 t20755)
(.right false 643125000000000000000000000
(.stop 159 t17762 t20757)
(.stop 159 t17762 t20758)))
(.right true 193437500000000000000000000
(.stop 95 t17763 t20755)
(.right false 643125000000000000000000000
(.left true 283569335937500000000000000
(.stop 127 t20761 t20757)
(.stop 127 t20762 t20757))
(.left true 283569335937500000000000000
(.stop 127 t20761 t20758)
(.stop 127 t20762 t20758)))))))))
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17764 t20677)
(.left false 156250000000000000000000000
(.stop 127 t17786 t20678)
(.right true 193437500000000000000000000
(.stop 63 t17787 t20679)
(.stop 127 t17787 t20680))))
(.right true 163750000000000000000000000
(.stop 63 t17765 t20677)
(.left false 156250000000000000000000000
(.stop 95 t17788 t20678)
(.stop 95 t20763 t20678))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17764 t20681)
(.left false 156250000000000000000000000
(.right true 193437500000000000000000000
(.stop 63 t17786 t20755)
(.stop 127 t17786 t20756))
(.right true 193437500000000000000000000
(.stop 63 t17787 t20755)
(.right false 643125000000000000000000000
(.stop 95 t17787 t20757)
(.stop 127 t17787 t20758)))))
(.right true 163750000000000000000000000
(.stop 63 t17765 t20681)
(.left false 156250000000000000000000000
(.stop 95 t17788 t20682)
(.left true 406967773437500000000000000
(.stop 127 t17789 t20682)
(.stop 95 t17790 t20682))))))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17738 t20677)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 63 t17766 t20679)
(.right false 557375000000000000000000000
(.stop 95 t17766 t20759)
(.stop 127 t17766 t20760)))
(.right true 193437500000000000000000000
(.stop 95 t17767 t20679)
(.right false 557375000000000000000000000
(.stop 127 t17767 t20759)
(.stop 159 t17767 t20760)))))
(.right true 163750000000000000000000000
(.stop 63 t17739 t20677)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 63 t17791 t20679)
(.stop 95 t17791 t20680))
(.right true 193437500000000000000000000
(.stop 63 t17792 t20679)
(.left true 406967773437500000000000000
(.stop 127 t17797 t20680)
(.stop 95 t17798 t20680))))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17738 t20681)
(.left false 218750000000000000000000000
(.right true 193437500000000000000000000
(.stop 63 t17766 t20755)
(.right false 643125000000000000000000000
(.stop 127 t17766 t20757)
(.left true 340522460937500000000000000
(.stop 127 t20764 t20758)
(.stop 127 t20765 t20758))))
(.right true 193437500000000000000000000
(.stop 95 t17767 t20755)
(.left true 340522460937500000000000000
(.right false 643125000000000000000000000
(.stop 127 t17793 t20757)
(.stop 191 t17793 t20758))
(.right false 643125000000000000000000000
(.stop 127 t17794 t20757)
(.stop 255 t17794 t20758))))))
(.right true 163750000000000000000000000
(.stop 63 t17739 t20681)
(.left false 218750000000000000000000000
(.left true 406967773437500000000000000
(.right true 193437500000000000000000000
(.stop 63 t17795 t20755)
(.right false 643125000000000000000000000
(.stop 95 t17795 t20757)
(.stop 95 t17795 t20758)))
(.stop 127 t17796 t20682))
(.left true 406967773437500000000000000
(.right true 193437500000000000000000000
(.stop 63 t17797 t20755)
(.right false 643125000000000000000000000
(.stop 127 t17797 t20757)
(.stop 159 t17797 t20758)))
(.right true 193437500000000000000000000
(.stop 63 t17798 t20755)
(.stop 159 t17798 t20756)))))))))))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 125000000000000000000000000
(.right false 171500000000000000000000000
(.stop 63 t17799 t20738)
(.left true 614609375000000000000000000
(.stop 63 t17240 t20766)
(.stop 47 t17242 t20766)))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.stop 47 t17243 t20738)
(.stop 47 t17244 t20738))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.stop 63 t17243 t20644)
(.stop 95 t17243 t20740))
(.stop 47 t17244 t20766))))
(.left false 125000000000000000000000000
(.stop 47 t17249 t20767)
(.left true 1070234375000000000000000000
(.stop 47 t17250 t20767)
(.stop 31 t17251 t20767))))
(.left true 823437500000000000000000000
(.right false 514500000000000000000000000
(.left false 125000000000000000000000000
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.stop 63 t17240 t20743)
(.stop 95 t17240 t20665))
(.stop 47 t17242 t20768))
(.left true 614609375000000000000000000
(.left false 187500000000000000000000000
(.right false 428750000000000000000000000
(.stop 63 t17245 t20743)
(.stop 95 t17245 t20665))
(.right false 428750000000000000000000000
(.stop 95 t17246 t20743)
(.left true 524433593750000000000000000
(.stop 95 t17803 t20665)
(.stop 63 t17804 t20665))))
(.stop 63 t17244 t20768)))
(.left false 125000000000000000000000000
(.left true 614609375000000000000000000
(.left false 62500000000000000000000000
(.right false 600250000000000000000000000
(.stop 63 t17805 t20675)
(.stop 63 t17805 t20676))
(.right false 600250000000000000000000000
(.stop 63 t17806 t20675)
(.left true 524433593750000000000000000
(.stop 63 t20769 t20676)
(.stop 63 t20770 t20676))))
(.stop 63 t17242 t20771))
(.left true 614609375000000000000000000
(.left false 187500000000000000000000000
(.right false 600250000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17808 t20675)
(.stop 63 t17809 t20675))
(.left true 524433593750000000000000000
(.stop 95 t17808 t20676)
(.stop 63 t17809 t20676)))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17803 t20677)
(.stop 95 t17803 t20678))
(.right true 163750000000000000000000000
(.stop 63 t17803 t20681)
(.left false 218750000000000000000000000
(.stop 95 t17810 t20682)
(.stop 127 t17811 t20682))))
(.right false 600250000000000000000000000
(.stop 63 t17804 t20675)
(.stop 63 t17804 t20676))))
(.left false 187500000000000000000000000
(.stop 63 t17247 t20771)
(.stop 63 t17248 t20771)))))
(.left false 125000000000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t17249 t20768)
(.stop 47 t17249 t20771))
(.right false 514500000000000000000000000
(.left true 1070234375000000000000000000
(.stop 47 t17250 t20768)
(.stop 31 t17251 t20768))
(.left true 1070234375000000000000000000
(.stop 47 t17250 t20771)
(.stop 31 t17251 t20771)))))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.left false 375000000000000000000000000
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t17255 t20640)
(.right true 163750000000000000000000000
(.stop 63 t17255 t20642)
(.right false 128625000000000000000000000
(.stop 95 t17255 t20652)
(.left false 312500000000000000000000000
(.stop 95 t17264 t20653)
(.stop 95 t17265 t20653)))))
(.left true 310859375000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t17256 t20640)
(.left false 312500000000000000000000000
(.stop 95 t17266 t20641)
(.right true 163750000000000000000000000
(.stop 63 t17267 t20642)
(.stop 95 t17267 t20643))))
(.right false 85750000000000000000000000
(.stop 95 t17257 t20640)
(.left false 312500000000000000000000000
(.stop 63 t17258 t20641)
(.stop 95 t17259 t20641)))))
(.left true 215937500000000000000000000
(.right false 257250000000000000000000000
(.right false 214375000000000000000000000
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17264 t20654)
(.stop 95 t17264 t20646))
(.right true 163750000000000000000000000
(.stop 63 t17265 t20654)
(.stop 127 t17265 t20646)))
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17264 t20655)
(.stop 127 t17264 t20647))
(.right true 163750000000000000000000000
(.stop 63 t17265 t20655)
(.right true 193437500000000000000000000
(.stop 95 t17265 t20657)
(.stop 127 t17265 t20658)))))
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17264 t20648)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17264 t20659)
(.stop 127 t17264 t20660))
(.right true 193437500000000000000000000
(.stop 95 t17264 t20661)
(.stop 159 t17264 t20662))))
(.right true 163750000000000000000000000
(.stop 95 t17265 t20648)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17265 t20659)
(.stop 159 t17265 t20660))
(.right true 193437500000000000000000000
(.stop 95 t17265 t20661)
(.left true 158984375000000000000000000
(.stop 127 t17835 t20662)
(.stop 159 t17836 t20662)))))))
(.right false 257250000000000000000000000
(.left true 310859375000000000000000000
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17266 t20645)
(.right false 214375000000000000000000000
(.stop 95 t17266 t20646)
(.stop 95 t17266 t20647)))
(.right true 163750000000000000000000000
(.stop 63 t17267 t20645)
(.right false 214375000000000000000000000
(.stop 95 t17267 t20646)
(.stop 159 t17267 t20647))))
(.left false 312500000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t17813 t20644)
(.stop 63 t17814 t20644))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17815 t20645)
(.stop 95 t17815 t20739))
(.stop 95 t17816 t20644))))
(.left true 310859375000000000000000000
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17266 t20648)
(.right false 300125000000000000000000000
(.left true 258652343750000000000000000
(.stop 95 t17817 t20650)
(.stop 95 t17818 t20650))
(.left true 258652343750000000000000000
(.stop 127 t17817 t20651)
(.stop 127 t17818 t20651))))
(.right true 163750000000000000000000000
(.stop 95 t17267 t20648)
(.right false 300125000000000000000000000
(.left true 258652343750000000000000000
(.stop 159 t17819 t20650)
(.stop 127 t17820 t20650))
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17819 t20661)
(.stop 127 t17819 t20662))
(.right true 193437500000000000000000000
(.stop 95 t17820 t20661)
(.stop 127 t17820 t20662))))))
(.left false 312500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17813 t20648)
(.stop 127 t17813 t20649))
(.stop 95 t17814 t20740))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17815 t20648)
(.right false 300125000000000000000000000
(.stop 95 t17815 t20650)
(.stop 159 t17815 t20651)))
(.right true 163750000000000000000000000
(.stop 63 t17816 t20648)
(.stop 127 t17816 t20649))))))))
(.right false 171500000000000000000000000
(.left true 215937500000000000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17260 t20684)
(.stop 95 t17260 t20685))
(.right true 163750000000000000000000000
(.stop 63 t17260 t20642)
(.right false 128625000000000000000000000
(.stop 127 t17260 t20652)
(.left false 437500000000000000000000000
(.stop 95 t17821 t20653)
(.stop 127 t17822 t20653)))))
(.right false 85750000000000000000000000
(.left true 310859375000000000000000000
(.left false 437500000000000000000000000
(.stop 95 t17270 t20640)
(.stop 95 t17271 t20640))
(.left false 437500000000000000000000000
(.stop 95 t17262 t20640)
(.stop 95 t17263 t20640)))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17261 t20642)
(.left false 437500000000000000000000000
(.right false 128625000000000000000000000
(.stop 95 t17270 t20652)
(.stop 95 t17270 t20653))
(.right false 128625000000000000000000000
(.stop 95 t17271 t20652)
(.stop 127 t17271 t20653))))
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17262 t20642)
(.stop 95 t17262 t20643))
(.right true 163750000000000000000000000
(.stop 63 t17263 t20642)
(.left true 372558593750000000000000000
(.stop 127 t17274 t20643)
(.stop 95 t17275 t20643)))))))
(.right false 257250000000000000000000000
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17260 t20654)
(.left false 437500000000000000000000000
(.stop 191 t17821 t20646)
(.right true 193437500000000000000000000
(.stop 95 t17822 t20772)
(.stop 127 t17822 t20773))))
(.right true 163750000000000000000000000
(.stop 95 t17260 t20655)
(.left false 437500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17821 t20657)
(.stop 127 t17821 t20658))
(.right true 193437500000000000000000000
(.stop 95 t17822 t20657)
(.stop 159 t17822 t20658)))))
(.left true 310859375000000000000000000
(.right false 214375000000000000000000000
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17270 t20654)
(.stop 127 t17270 t20646))
(.right true 163750000000000000000000000
(.stop 95 t17271 t20654)
(.right true 193437500000000000000000000
(.stop 95 t17271 t20772)
(.stop 127 t17271 t20773))))
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17270 t20655)
(.right true 193437500000000000000000000
(.stop 95 t17270 t20657)
(.stop 127 t17270 t20658)))
(.right true 163750000000000000000000000
(.stop 95 t17271 t20655)
(.right true 193437500000000000000000000
(.stop 95 t17271 t20657)
(.left true 258652343750000000000000000
(.stop 127 t17829 t20658)
(.stop 127 t17830 t20658))))))
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17262 t20645)
(.left true 372558593750000000000000000
(.right false 214375000000000000000000000
(.stop 95 t17272 t20646)
(.stop 127 t17272 t20647))
(.stop 95 t17273 t20739)))
(.right true 163750000000000000000000000
(.stop 95 t17263 t20645)
(.right false 214375000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t17274 t20646)
(.stop 95 t17275 t20646))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17274 t20657)
(.stop 127 t17274 t20658))
(.stop 127 t17275 t20647)))))))
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17260 t20648)
(.right false 300125000000000000000000000
(.left false 437500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17821 t20659)
(.stop 191 t17821 t20660))
(.right true 193437500000000000000000000
(.stop 95 t17822 t20659)
(.left true 158984375000000000000000000
(.stop 127 t17852 t20660)
(.stop 159 t17853 t20660))))
(.left false 437500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17821 t20661)
(.left true 158984375000000000000000000
(.stop 127 t17850 t20662)
(.stop 159 t17851 t20662)))
(.right true 193437500000000000000000000
(.stop 95 t17822 t20661)
(.left true 158984375000000000000000000
(.stop 127 t17852 t20662)
(.stop 191 t17853 t20662))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17261 t20648)
(.left false 437500000000000000000000000
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17270 t20659)
(.left true 258652343750000000000000000
(.stop 127 t17827 t20660)
(.stop 127 t17828 t20660)))
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17827 t20661)
(.stop 159 t17827 t20662))
(.right true 193437500000000000000000000
(.stop 95 t17828 t20661)
(.stop 159 t17828 t20662))))
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17271 t20659)
(.left true 258652343750000000000000000
(.stop 159 t17829 t20660)
(.stop 159 t17830 t20660)))
(.right true 193437500000000000000000000
(.stop 95 t17271 t20661)
(.left true 258652343750000000000000000
(.stop 159 t17829 t20662)
(.stop 191 t17830 t20662))))))
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17272 t20648)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17272 t20659)
(.stop 127 t17272 t20660))
(.right true 193437500000000000000000000
(.stop 95 t17272 t20661)
(.stop 127 t17272 t20662))))
(.right true 163750000000000000000000000
(.stop 63 t17273 t20648)
(.right false 300125000000000000000000000
(.stop 95 t17273 t20650)
(.stop 159 t17273 t20651))))
(.right true 163750000000000000000000000
(.stop 95 t17263 t20648)
(.left true 372558593750000000000000000
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17274 t20659)
(.stop 127 t17274 t20660))
(.right true 193437500000000000000000000
(.stop 95 t17274 t20661)
(.stop 191 t17274 t20662)))
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17275 t20659)
(.stop 127 t17275 t20660))
(.right true 193437500000000000000000000
(.stop 95 t17275 t20661)
(.stop 127 t17275 t20662)))))))))))
(.right false 514500000000000000000000000
(.left false 375000000000000000000000000
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17264 t20663)
(.left true 158984375000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17831 t20668)
(.stop 159 t17831 t20669))
(.right true 193437500000000000000000000
(.stop 95 t17832 t20668)
(.right false 385875000000000000000000000
(.stop 159 t17832 t20672)
(.stop 159 t17832 t20673)))))
(.right true 163750000000000000000000000
(.stop 95 t17265 t20663)
(.right true 193437500000000000000000000
(.stop 95 t17265 t20668)
(.right false 385875000000000000000000000
(.left true 158984375000000000000000000
(.stop 127 t17835 t20672)
(.stop 159 t17836 t20672))
(.left true 158984375000000000000000000
(.stop 127 t17835 t20673)
(.stop 191 t17836 t20673))))))
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17264 t20666)
(.left true 158984375000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17831 t20670)
(.stop 159 t17831 t20671))
(.right true 193437500000000000000000000
(.stop 95 t17832 t20670)
(.right false 471625000000000000000000000
(.stop 191 t17832 t20689)
(.left true 182714843750000000000000000
(.stop 127 t17867 t20690)
(.stop 159 t17868 t20690))))))
(.right true 163750000000000000000000000
(.stop 95 t17265 t20666)
(.left true 158984375000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17835 t20670)
(.stop 159 t17835 t20671))
(.right true 193437500000000000000000000
(.stop 95 t17836 t20670)
(.right false 471625000000000000000000000
(.stop 255 t17836 t20689)
(.stop 255 t17836 t20690)))))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.left false 312500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17266 t20663)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17817 t20668)
(.right false 385875000000000000000000000
(.stop 127 t17817 t20672)
(.stop 159 t17817 t20673)))
(.right false 385875000000000000000000000
(.stop 191 t17818 t20741)
(.right true 193437500000000000000000000
(.stop 95 t17818 t20744)
(.stop 127 t17818 t20673)))))
(.right true 163750000000000000000000000
(.stop 95 t17267 t20663)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17819 t20668)
(.right false 385875000000000000000000000
(.stop 159 t17819 t20672)
(.stop 159 t17819 t20673)))
(.right true 193437500000000000000000000
(.stop 95 t17820 t20668)
(.right false 385875000000000000000000000
(.stop 159 t17820 t20672)
(.left false 343750000000000000000000000
(.stop 127 t17839 t20673)
(.stop 159 t17840 t20673)))))))
(.left false 312500000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17817 t20666)
(.right true 193437500000000000000000000
(.stop 95 t17817 t20670)
(.right false 471625000000000000000000000
(.stop 159 t17817 t20689)
(.stop 191 t17817 t20690))))
(.right true 163750000000000000000000000
(.stop 63 t17818 t20666)
(.right true 193437500000000000000000000
(.stop 95 t17818 t20670)
(.left false 281250000000000000000000000
(.right false 471625000000000000000000000
(.stop 127 t17837 t20689)
(.stop 127 t17837 t20690))
(.right false 471625000000000000000000000
(.stop 127 t17838 t20689)
(.stop 159 t17838 t20690))))))
(.right true 163750000000000000000000000
(.stop 95 t17267 t20666)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17819 t20670)
(.right false 471625000000000000000000000
(.stop 191 t17819 t20689)
(.stop 255 t17819 t20690)))
(.right true 193437500000000000000000000
(.stop 95 t17820 t20670)
(.right false 471625000000000000000000000
(.left false 343750000000000000000000000
(.stop 159 t17839 t20689)
(.stop 159 t17840 t20689))
(.left false 343750000000000000000000000
(.stop 191 t17839 t20690)
(.stop 255 t17840 t20690))))))))
(.left false 312500000000000000000000000
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17813 t20663)
(.right false 385875000000000000000000000
(.stop 127 t17813 t20741)
(.right true 193437500000000000000000000
(.stop 63 t17813 t20744)
(.stop 127 t17813 t20673))))
(.right true 163750000000000000000000000
(.stop 63 t17814 t20663)
(.right false 385875000000000000000000000
(.stop 95 t17814 t20741)
(.stop 95 t17814 t20742))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17813 t20666)
(.left false 281250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17841 t20670)
(.right false 471625000000000000000000000
(.stop 95 t17841 t20689)
(.stop 127 t17841 t20690)))
(.right true 193437500000000000000000000
(.stop 95 t17842 t20670)
(.right false 471625000000000000000000000
(.stop 127 t17842 t20689)
(.stop 127 t17842 t20690)))))
(.right true 163750000000000000000000000
(.stop 63 t17814 t20666)
(.left false 281250000000000000000000000
(.right true 193437500000000000000000000
(.stop 63 t17843 t20670)
(.stop 127 t17843 t20671))
(.right true 193437500000000000000000000
(.stop 63 t17844 t20670)
(.right false 471625000000000000000000000
(.stop 95 t17844 t20689)
(.stop 127 t17844 t20690)))))))
(.right false 428750000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17815 t20663)
(.right false 385875000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17815 t20774)
(.stop 127 t17815 t20672))
(.right true 193437500000000000000000000
(.stop 95 t17815 t20744)
(.stop 191 t17815 t20673))))
(.right true 163750000000000000000000000
(.stop 63 t17816 t20663)
(.right false 385875000000000000000000000
(.stop 127 t17816 t20741)
(.left false 343750000000000000000000000
(.stop 95 t17846 t20742)
(.stop 127 t17847 t20742)))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17815 t20666)
(.right true 193437500000000000000000000
(.stop 95 t17815 t20670)
(.right false 471625000000000000000000000
(.left false 343750000000000000000000000
(.stop 127 t17848 t20689)
(.stop 159 t17849 t20689))
(.left false 343750000000000000000000000
(.stop 159 t17848 t20690)
(.left true 340522460937500000000000000
(.stop 159 t17889 t20690)
(.stop 127 t17890 t20690))))))
(.right true 163750000000000000000000000
(.stop 95 t17816 t20666)
(.left false 343750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17846 t20670)
(.right false 471625000000000000000000000
(.stop 127 t17846 t20689)
(.stop 127 t17846 t20690)))
(.right true 193437500000000000000000000
(.stop 95 t17847 t20670)
(.right false 471625000000000000000000000
(.stop 127 t17847 t20689)
(.stop 255 t17847 t20690))))))))))
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17260 t20663)
(.left false 437500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17821 t20668)
(.right false 385875000000000000000000000
(.left true 158984375000000000000000000
(.stop 127 t17850 t20672)
(.stop 191 t17851 t20672))
(.left true 158984375000000000000000000
(.stop 127 t17850 t20673)
(.stop 255 t17851 t20673))))
(.right true 193437500000000000000000000
(.stop 95 t17822 t20668)
(.right false 385875000000000000000000000
(.left true 158984375000000000000000000
(.stop 159 t17852 t20672)
(.stop 255 t17853 t20672))
(.left true 158984375000000000000000000
(.stop 159 t17852 t20673)
(.stop 255 t17853 t20673))))))
(.right true 163750000000000000000000000
(.stop 95 t17260 t20666)
(.left false 437500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17821 t20670)
(.left true 158984375000000000000000000
(.stop 191 t17850 t20671)
(.right false 471625000000000000000000000
(.stop 255 t17851 t20689)
(.stop 191 t17851 t20690))))
(.right true 193437500000000000000000000
(.stop 127 t17822 t20670)
(.left true 158984375000000000000000000
(.stop 191 t17852 t20671)
(.right false 471625000000000000000000000
(.stop 191 t17853 t20689)
(.stop 191 t17853 t20690)))))))
(.left true 310859375000000000000000000
(.right false 428750000000000000000000000
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17270 t20663)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17827 t20668)
(.right false 385875000000000000000000000
(.stop 159 t17827 t20672)
(.stop 191 t17827 t20673)))
(.right true 193437500000000000000000000
(.stop 95 t17828 t20668)
(.right false 385875000000000000000000000
(.stop 191 t17828 t20672)
(.left false 406250000000000000000000000
(.stop 159 t17854 t20673)
(.stop 159 t17855 t20673))))))
(.right true 163750000000000000000000000
(.stop 95 t17271 t20663)
(.right true 193437500000000000000000000
(.stop 127 t17271 t20668)
(.left true 258652343750000000000000000
(.right false 385875000000000000000000000
(.stop 191 t17829 t20672)
(.stop 191 t17829 t20673))
(.right false 385875000000000000000000000
(.stop 255 t17830 t20672)
(.left false 468750000000000000000000000
(.stop 191 t20775 t20673)
(.stop 191 t20776 t20673)))))))
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17270 t20666)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17827 t20670)
(.right false 471625000000000000000000000
(.stop 191 t17827 t20689)
(.stop 191 t17827 t20690)))
(.right true 193437500000000000000000000
(.stop 95 t17828 t20670)
(.right false 471625000000000000000000000
(.left false 406250000000000000000000000
(.stop 191 t17854 t20689)
(.stop 191 t17855 t20689))
(.left false 406250000000000000000000000
(.stop 191 t17854 t20690)
(.stop 191 t17855 t20690))))))
(.right true 163750000000000000000000000
(.stop 95 t17271 t20666)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17829 t20670)
(.right false 471625000000000000000000000
(.stop 191 t17829 t20689)
(.stop 191 t17829 t20690)))
(.right true 193437500000000000000000000
(.stop 95 t17830 t20670)
(.right false 471625000000000000000000000
(.left false 468750000000000000000000000
(.stop 191 t20775 t20689)
(.stop 191 t20776 t20689))
(.left false 468750000000000000000000000
(.stop 191 t20775 t20690)
(.stop 191 t20776 t20690))))))))
(.right false 428750000000000000000000000
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17272 t20663)
(.right true 193437500000000000000000000
(.stop 95 t17272 t20668)
(.right false 385875000000000000000000000
(.stop 159 t17272 t20672)
(.left false 406250000000000000000000000
(.stop 127 t17857 t20673)
(.stop 159 t17858 t20673)))))
(.right true 163750000000000000000000000
(.stop 95 t17273 t20663)
(.right true 193437500000000000000000000
(.stop 95 t17273 t20668)
(.right false 385875000000000000000000000
(.stop 127 t17273 t20672)
(.left false 406250000000000000000000000
(.stop 127 t17859 t20673)
(.stop 127 t17860 t20673))))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17274 t20663)
(.right true 193437500000000000000000000
(.stop 95 t17274 t20668)
(.right false 385875000000000000000000000
(.stop 255 t17274 t20672)
(.left false 468750000000000000000000000
(.stop 159 t17861 t20673)
(.stop 191 t17862 t20673)))))
(.right true 163750000000000000000000000
(.stop 95 t17275 t20663)
(.right true 193437500000000000000000000
(.stop 95 t17275 t20668)
(.right false 385875000000000000000000000
(.stop 191 t17275 t20672)
(.left false 468750000000000000000000000
(.stop 159 t20777 t20673)
(.stop 159 t20778 t20673)))))))
(.left false 437500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17272 t20666)
(.right true 193437500000000000000000000
(.stop 95 t17272 t20670)
(.right false 471625000000000000000000000
(.left false 406250000000000000000000000
(.stop 191 t17857 t20689)
(.stop 255 t17858 t20689))
(.left false 406250000000000000000000000
(.left true 340522460937500000000000000
(.stop 159 t17910 t20690)
(.stop 159 t17911 t20690))
(.left true 340522460937500000000000000
(.stop 159 t17912 t20690)
(.stop 159 t17913 t20690))))))
(.right true 163750000000000000000000000
(.stop 95 t17273 t20666)
(.right true 193437500000000000000000000
(.stop 95 t17273 t20670)
(.left false 406250000000000000000000000
(.right false 471625000000000000000000000
(.stop 159 t17859 t20689)
(.left true 406967773437500000000000000
(.stop 127 t17914 t20690)
(.stop 127 t17915 t20690)))
(.right false 471625000000000000000000000
(.stop 159 t17860 t20689)
(.left true 406967773437500000000000000
(.stop 159 t17916 t20690)
(.stop 127 t17917 t20690)))))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17274 t20666)
(.right true 193437500000000000000000000
(.stop 95 t17274 t20670)
(.right false 471625000000000000000000000
(.left false 468750000000000000000000000
(.stop 255 t17861 t20689)
(.stop 255 t17862 t20689))
(.left true 340522460937500000000000000
(.stop 255 t17863 t20690)
(.left false 468750000000000000000000000
(.stop 159 t17928 t20690)
(.stop 159 t17929 t20690))))))
(.right true 163750000000000000000000000
(.stop 95 t17275 t20666)
(.right true 193437500000000000000000000
(.stop 95 t17275 t20670)
(.right false 471625000000000000000000000
(.left true 406967773437500000000000000
(.stop 255 t17865 t20689)
(.stop 159 t17866 t20689))
(.left true 406967773437500000000000000
(.left false 468750000000000000000000000
(.stop 159 t17930 t20690)
(.stop 159 t17931 t20690))
(.left false 468750000000000000000000000
(.stop 127 t17932 t20690)
(.stop 159 t17933 t20690))))))))))))
(.left false 375000000000000000000000000
(.left true 215937500000000000000000000
(.left false 312500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17264 t20677)
(.left true 158984375000000000000000000
(.stop 191 t17831 t20678)
(.right true 193437500000000000000000000
(.stop 95 t17832 t20679)
(.left true 182714843750000000000000000
(.stop 159 t17867 t20680)
(.stop 191 t17868 t20680)))))
(.left true 158984375000000000000000000
(.stop 159 t17831 t20676)
(.right true 163750000000000000000000000
(.stop 95 t17832 t20681)
(.left true 182714843750000000000000000
(.stop 159 t17867 t20682)
(.stop 319 t17868 t20682)))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17265 t20677)
(.left true 158984375000000000000000000
(.stop 191 t17835 t20678)
(.right true 193437500000000000000000000
(.stop 95 t17836 t20679)
(.left true 182714843750000000000000000
(.stop 159 t17869 t20680)
(.stop 191 t17870 t20680)))))
(.left true 158984375000000000000000000
(.stop 191 t17835 t20676)
(.right true 163750000000000000000000000
(.stop 95 t17836 t20681)
(.left true 182714843750000000000000000
(.stop 159 t17869 t20682)
(.stop 191 t17870 t20682))))))
(.left true 310859375000000000000000000
(.left false 312500000000000000000000000
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17817 t20677)
(.right true 193437500000000000000000000
(.stop 95 t17817 t20679)
(.left false 281250000000000000000000000
(.stop 191 t17871 t20680)
(.stop 191 t17872 t20680))))
(.right true 163750000000000000000000000
(.stop 95 t17818 t20677)
(.left false 281250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17837 t20679)
(.right false 557375000000000000000000000
(.stop 191 t17837 t20759)
(.stop 319 t17837 t20760)))
(.right true 193437500000000000000000000
(.stop 95 t17838 t20679)
(.right false 557375000000000000000000000
(.stop 255 t17838 t20759)
(.left true 283569335937500000000000000
(.stop 127 t20779 t20760)
(.stop 159 t20780 t20760)))))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17817 t20681)
(.left false 281250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17871 t20755)
(.stop 159 t17871 t20756))
(.right true 193437500000000000000000000
(.stop 95 t17872 t20755)
(.stop 159 t17872 t20756))))
(.right true 163750000000000000000000000
(.stop 95 t17818 t20681)
(.left false 281250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17837 t20755)
(.right false 643125000000000000000000000
(.left true 283569335937500000000000000
(.stop 127 t20781 t20757)
(.stop 127 t20782 t20757))
(.left true 283569335937500000000000000
(.stop 127 t20781 t20758)
(.stop 159 t20782 t20758))))
(.right true 193437500000000000000000000
(.stop 95 t17838 t20755)
(.right false 643125000000000000000000000
(.left true 283569335937500000000000000
(.stop 127 t20779 t20757)
(.stop 159 t20780 t20757))
(.left true 283569335937500000000000000
(.stop 127 t20779 t20758)
(.stop 159 t20780 t20758))))))))
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17819 t20677)
(.right true 193437500000000000000000000
(.stop 95 t17819 t20679)
(.left false 343750000000000000000000000
(.stop 191 t17873 t20680)
(.stop 191 t17874 t20680))))
(.right true 163750000000000000000000000
(.stop 95 t17820 t20677)
(.right true 193437500000000000000000000
(.stop 95 t17820 t20679)
(.left false 343750000000000000000000000
(.right false 557375000000000000000000000
(.stop 319 t17839 t20759)
(.left true 283569335937500000000000000
(.stop 159 t20783 t20760)
(.stop 159 t20784 t20760)))
(.right false 557375000000000000000000000
(.stop 255 t17840 t20759)
(.stop 255 t17840 t20760))))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17819 t20681)
(.right true 193437500000000000000000000
(.stop 95 t17819 t20755)
(.left false 343750000000000000000000000
(.stop 159 t17873 t20756)
(.stop 159 t17874 t20756))))
(.right true 163750000000000000000000000
(.stop 95 t17820 t20681)
(.left false 343750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17839 t20755)
(.right false 643125000000000000000000000
(.left true 283569335937500000000000000
(.stop 127 t20783 t20757)
(.stop 159 t20784 t20757))
(.stop 319 t17839 t20758)))
(.right true 193437500000000000000000000
(.stop 95 t17840 t20755)
(.right false 643125000000000000000000000
(.stop 255 t17840 t20757)
(.stop 255 t17840 t20758))))))))
(.left false 312500000000000000000000000
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17813 t20677)
(.left false 281250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17841 t20679)
(.right false 557375000000000000000000000
(.stop 159 t17841 t20759)
(.left true 340522460937500000000000000
(.stop 159 t17883 t20760)
(.stop 127 t17884 t20760))))
(.right true 193437500000000000000000000
(.stop 95 t17842 t20679)
(.right false 557375000000000000000000000
(.left true 340522460937500000000000000
(.stop 159 t17877 t20759)
(.stop 127 t17878 t20759))
(.left true 340522460937500000000000000
(.stop 191 t17877 t20760)
(.stop 159 t17878 t20760))))))
(.right true 163750000000000000000000000
(.stop 63 t17814 t20677)
(.left false 281250000000000000000000000
(.right true 193437500000000000000000000
(.stop 63 t17843 t20679)
(.left true 406967773437500000000000000
(.right false 557375000000000000000000000
(.stop 95 t17879 t20759)
(.stop 127 t17879 t20760))
(.stop 95 t17880 t20680)))
(.right true 193437500000000000000000000
(.stop 95 t17844 t20679)
(.left true 406967773437500000000000000
(.right false 557375000000000000000000000
(.stop 127 t17881 t20759)
(.stop 159 t17881 t20760))
(.stop 159 t17882 t20680))))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17813 t20681)
(.left false 281250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17841 t20755)
(.left true 340522460937500000000000000
(.right false 643125000000000000000000000
(.stop 191 t17883 t20757)
(.right true 212734375000000000000000000
(.stop 95 t17883 t20785)
(.stop 159 t17883 t20786)))
(.right false 643125000000000000000000000
(.stop 359 t17884 t20757)
(.right true 212734375000000000000000000
(.stop 95 t17884 t20785)
(.left false 265625000000000000000000000
(.stop 127 t20787 t20786)
(.stop 159 t20788 t20786))))))
(.right true 193437500000000000000000000
(.stop 95 t17842 t20755)
(.left true 340522460937500000000000000
(.right false 643125000000000000000000000
(.stop 319 t17877 t20757)
(.right true 212734375000000000000000000
(.stop 95 t17877 t20785)
(.stop 191 t17877 t20786)))
(.right false 643125000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t17878 t20789)
(.stop 255 t17878 t20790))
(.right true 212734375000000000000000000
(.stop 95 t17878 t20785)
(.left false 296875000000000000000000000
(.stop 319 t20791 t20786)
(.left true 356243896484375000000000000
(.stop 159 t20792 t20786)
(.stop 191 t20793 t20786)))))))))
(.right true 163750000000000000000000000
(.stop 63 t17814 t20681)
(.left false 281250000000000000000000000
(.left true 406967773437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t17879 t20755)
(.right false 643125000000000000000000000
(.stop 191 t17879 t20757)
(.right true 212734375000000000000000000
(.stop 95 t17879 t20785)
(.left false 265625000000000000000000000
(.stop 127 t20794 t20786)
(.stop 159 t20795 t20786)))))
(.right true 193437500000000000000000000
(.stop 63 t17880 t20755)
(.right false 643125000000000000000000000
(.stop 95 t17880 t20757)
(.stop 159 t17880 t20758))))
(.left true 406967773437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t17881 t20755)
(.right false 643125000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t17881 t20789)
(.stop 255 t17881 t20790))
(.right true 212734375000000000000000000
(.stop 95 t17881 t20785)
(.left false 296875000000000000000000000
(.stop 255 t20796 t20786)
(.left true 389466552734375000000000000
(.stop 191 t20797 t20786)
(.stop 159 t20798 t20786))))))
(.right true 193437500000000000000000000
(.stop 95 t17882 t20755)
(.right false 643125000000000000000000000
(.stop 159 t17882 t20757)
(.right true 212734375000000000000000000
(.stop 95 t17882 t20785)
(.left false 296875000000000000000000000
(.stop 127 t20799 t20786)
(.stop 159 t20800 t20786))))))))))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17815 t20677)
(.left false 343750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17848 t20679)
(.right false 557375000000000000000000000
(.left true 340522460937500000000000000
(.stop 159 t17887 t20759)
(.stop 159 t17888 t20759))
(.left true 340522460937500000000000000
(.stop 255 t17887 t20760)
(.right true 212734375000000000000000000
(.stop 95 t17888 t20801)
(.stop 159 t17888 t20802)))))
(.right true 193437500000000000000000000
(.stop 95 t17849 t20679)
(.right false 557375000000000000000000000
(.left true 340522460937500000000000000
(.stop 191 t17889 t20759)
(.stop 191 t17890 t20759))
(.left true 340522460937500000000000000
(.stop 255 t17889 t20760)
(.right true 212734375000000000000000000
(.stop 95 t17890 t20801)
(.stop 191 t17890 t20802)))))))
(.right true 163750000000000000000000000
(.stop 95 t17816 t20677)
(.left false 343750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17846 t20679)
(.left true 406967773437500000000000000
(.right false 557375000000000000000000000
(.stop 127 t17891 t20759)
(.stop 255 t17891 t20760))
(.right false 557375000000000000000000000
(.stop 127 t17892 t20759)
(.stop 127 t17892 t20760))))
(.right true 193437500000000000000000000
(.stop 95 t17847 t20679)
(.left true 406967773437500000000000000
(.right false 557375000000000000000000000
(.stop 159 t17893 t20759)
(.right true 212734375000000000000000000
(.stop 95 t17893 t20801)
(.stop 159 t17893 t20802)))
(.right false 557375000000000000000000000
(.stop 127 t17894 t20759)
(.stop 191 t17894 t20760)))))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17815 t20681)
(.left false 343750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17848 t20755)
(.left true 340522460937500000000000000
(.right false 643125000000000000000000000
(.stop 359 t17887 t20757)
(.stop 359 t17887 t20758))
(.right false 643125000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t17888 t20789)
(.left false 328125000000000000000000000
(.stop 191 t20803 t20790)
(.stop 191 t20804 t20790)))
(.right true 212734375000000000000000000
(.stop 95 t17888 t20785)
(.left false 328125000000000000000000000
(.left true 356243896484375000000000000
(.stop 159 t20805 t20786)
(.stop 191 t20806 t20786))
(.left true 356243896484375000000000000
(.stop 159 t20807 t20786)
(.stop 191 t20808 t20786)))))))
(.right true 193437500000000000000000000
(.stop 95 t17849 t20755)
(.left true 340522460937500000000000000
(.right false 643125000000000000000000000
(.stop 255 t17889 t20757)
(.stop 255 t17889 t20758))
(.right false 643125000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t17890 t20789)
(.left false 359375000000000000000000000
(.stop 191 t17897 t20790)
(.stop 191 t17898 t20790)))
(.right true 212734375000000000000000000
(.stop 95 t17890 t20785)
(.left false 359375000000000000000000000
(.stop 319 t17897 t20786)
(.stop 255 t17898 t20786))))))))
(.right true 163750000000000000000000000
(.stop 95 t17816 t20681)
(.left false 343750000000000000000000000
(.left true 406967773437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t17891 t20755)
(.right false 643125000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t17891 t20789)
(.stop 319 t17891 t20790))
(.right true 212734375000000000000000000
(.stop 95 t17891 t20785)
(.left false 328125000000000000000000000
(.left true 389466552734375000000000000
(.stop 255 t20809 t20786)
(.stop 191 t20810 t20786))
(.left true 389466552734375000000000000
(.stop 255 t20811 t20786)
(.stop 255 t20812 t20786))))))
(.right true 193437500000000000000000000
(.stop 95 t17892 t20755)
(.right false 643125000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t17892 t20789)
(.stop 191 t17892 t20790))
(.right true 212734375000000000000000000
(.stop 95 t17892 t20785)
(.left false 328125000000000000000000000
(.left true 425062255859375000000000000
(.stop 159 t20813 t20786)
(.stop 127 t20814 t20786))
(.left true 425062255859375000000000000
(.stop 191 t20815 t20786)
(.stop 127 t20816 t20786)))))))
(.left true 406967773437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t17893 t20755)
(.right false 643125000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t17893 t20789)
(.left true 389466552734375000000000000
(.stop 255 t17903 t20790)
(.stop 191 t20817 t20790)))
(.right true 212734375000000000000000000
(.stop 95 t17893 t20785)
(.left true 389466552734375000000000000
(.left false 359375000000000000000000000
(.stop 255 t20818 t20786)
(.stop 255 t20819 t20786))
(.left false 359375000000000000000000000
(.stop 255 t17904 t20786)
(.stop 255 t17905 t20786))))))
(.right true 193437500000000000000000000
(.stop 95 t17894 t20755)
(.right false 643125000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t17894 t20789)
(.stop 319 t17894 t20790))
(.right true 212734375000000000000000000
(.stop 95 t17894 t20785)
(.left true 425062255859375000000000000
(.left false 359375000000000000000000000
(.stop 255 t20820 t20786)
(.stop 255 t20821 t20786))
(.left false 359375000000000000000000000
(.stop 159 t20822 t20786)
(.stop 191 t20823 t20786))))))))))))))
(.left true 215937500000000000000000000
(.right false 600250000000000000000000000
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17821 t20677)
(.left true 158984375000000000000000000
(.stop 191 t17850 t20678)
(.right true 193437500000000000000000000
(.stop 95 t17851 t20679)
(.stop 319 t17851 t20680))))
(.right true 163750000000000000000000000
(.stop 95 t17822 t20677)
(.left true 158984375000000000000000000
(.stop 191 t17852 t20678)
(.right true 193437500000000000000000000
(.stop 95 t17853 t20679)
(.stop 255 t17853 t20680)))))
(.left false 437500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17821 t20681)
(.left true 158984375000000000000000000
(.stop 159 t17850 t20682)
(.right true 193437500000000000000000000
(.stop 95 t17851 t20755)
(.stop 191 t17851 t20756))))
(.right true 163750000000000000000000000
(.stop 95 t17822 t20681)
(.left true 158984375000000000000000000
(.stop 159 t17852 t20682)
(.stop 255 t17853 t20682)))))
(.left true 310859375000000000000000000
(.left false 437500000000000000000000000
(.right false 600250000000000000000000000
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17827 t20677)
(.right true 193437500000000000000000000
(.stop 95 t17827 t20679)
(.right false 557375000000000000000000000
(.stop 191 t17827 t20759)
(.stop 159 t17827 t20760))))
(.right true 163750000000000000000000000
(.stop 95 t17828 t20677)
(.right true 193437500000000000000000000
(.stop 95 t17828 t20679)
(.right false 557375000000000000000000000
(.left false 406250000000000000000000000
(.stop 255 t17854 t20759)
(.stop 191 t17855 t20759))
(.left false 406250000000000000000000000
(.stop 255 t17854 t20760)
(.stop 191 t17855 t20760))))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17827 t20681)
(.right true 193437500000000000000000000
(.stop 95 t17827 t20755)
(.stop 191 t17827 t20756)))
(.right true 163750000000000000000000000
(.stop 95 t17828 t20681)
(.right true 193437500000000000000000000
(.stop 95 t17828 t20755)
(.left false 406250000000000000000000000
(.right false 643125000000000000000000000
(.stop 191 t17854 t20757)
(.stop 191 t17854 t20758))
(.stop 255 t17855 t20756))))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17271 t20677)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17829 t20679)
(.stop 255 t17829 t20680))
(.right true 193437500000000000000000000
(.stop 95 t17830 t20679)
(.right false 557375000000000000000000000
(.stop 319 t17830 t20759)
(.stop 255 t17830 t20760)))))
(.left true 258652343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17829 t20681)
(.stop 255 t17829 t20682))
(.right true 163750000000000000000000000
(.stop 95 t17830 t20681)
(.right true 193437500000000000000000000
(.stop 95 t17830 t20755)
(.left true 283569335937500000000000000
(.stop 159 t17908 t20756)
(.stop 191 t17909 t20756)))))))
(.left false 437500000000000000000000000
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17272 t20677)
(.right true 193437500000000000000000000
(.stop 95 t17272 t20679)
(.left false 406250000000000000000000000
(.right false 557375000000000000000000000
(.left true 340522460937500000000000000
(.stop 191 t17910 t20759)
(.stop 191 t17911 t20759))
(.left true 340522460937500000000000000
(.stop 191 t17910 t20760)
(.right true 212734375000000000000000000
(.stop 95 t17911 t20801)
(.stop 191 t17911 t20802))))
(.right false 557375000000000000000000000
(.left true 340522460937500000000000000
(.stop 159 t17912 t20759)
(.stop 191 t17913 t20759))
(.left true 340522460937500000000000000
(.stop 191 t17912 t20760)
(.stop 255 t17913 t20760))))))
(.right true 163750000000000000000000000
(.stop 95 t17273 t20677)
(.left false 406250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17859 t20679)
(.left true 406967773437500000000000000
(.right false 557375000000000000000000000
(.stop 191 t17914 t20759)
(.stop 319 t17914 t20760))
(.right false 557375000000000000000000000
(.stop 159 t17915 t20759)
(.stop 255 t17915 t20760))))
(.right true 193437500000000000000000000
(.stop 95 t17860 t20679)
(.left true 406967773437500000000000000
(.right false 557375000000000000000000000
(.stop 191 t17916 t20759)
(.stop 359 t17916 t20760))
(.right false 557375000000000000000000000
(.stop 159 t17917 t20759)
(.stop 255 t17917 t20760)))))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17272 t20681)
(.right true 193437500000000000000000000
(.stop 95 t17272 t20755)
(.left false 406250000000000000000000000
(.left true 340522460937500000000000000
(.right false 643125000000000000000000000
(.stop 191 t17910 t20757)
(.stop 191 t17910 t20758))
(.right false 643125000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t17911 t20789)
(.stop 255 t17911 t20790))
(.right true 212734375000000000000000000
(.stop 95 t17911 t20785)
(.stop 255 t17911 t20786))))
(.left true 340522460937500000000000000
(.stop 319 t17912 t20756)
(.right false 643125000000000000000000000
(.stop 255 t17913 t20757)
(.stop 255 t17913 t20758))))))
(.right true 163750000000000000000000000
(.stop 95 t17273 t20681)
(.left false 406250000000000000000000000
(.left true 406967773437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t17914 t20755)
(.right false 643125000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t17914 t20789)
(.left true 389466552734375000000000000
(.stop 255 t17918 t20790)
(.stop 191 t20824 t20790)))
(.right true 212734375000000000000000000
(.stop 95 t17914 t20785)
(.left true 389466552734375000000000000
(.stop 319 t17918 t20786)
(.left false 390625000000000000000000000
(.stop 255 t17919 t20786)
(.stop 255 t17920 t20786))))))
(.right true 193437500000000000000000000
(.stop 95 t17915 t20755)
(.right false 643125000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t17915 t20789)
(.left true 425062255859375000000000000
(.stop 191 t20825 t20790)
(.stop 159 t17923 t20790)))
(.right true 212734375000000000000000000
(.stop 95 t17915 t20785)
(.left true 425062255859375000000000000
(.left false 390625000000000000000000000
(.stop 255 t17921 t20786)
(.stop 191 t17922 t20786))
(.left false 390625000000000000000000000
(.stop 191 t20826 t20786)
(.stop 191 t20827 t20786)))))))
(.left true 406967773437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t17916 t20755)
(.right false 643125000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t17916 t20789)
(.stop 319 t17916 t20790))
(.right true 212734375000000000000000000
(.stop 95 t17916 t20785)
(.left true 389466552734375000000000000
(.stop 191 t17924 t20786)
(.stop 255 t17925 t20786)))))
(.right true 193437500000000000000000000
(.stop 95 t17917 t20755)
(.right false 643125000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t17917 t20789)
(.stop 255 t17917 t20790))
(.right true 212734375000000000000000000
(.stop 95 t17917 t20785)
(.left true 425062255859375000000000000
(.stop 319 t17926 t20786)
(.stop 255 t17927 t20786))))))))))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17274 t20677)
(.right true 193437500000000000000000000
(.stop 127 t17274 t20679)
(.right false 557375000000000000000000000
(.left true 340522460937500000000000000
(.stop 255 t17863 t20759)
(.left false 468750000000000000000000000
(.stop 191 t17928 t20759)
(.stop 159 t17929 t20759)))
(.left true 340522460937500000000000000
(.stop 255 t17863 t20760)
(.left false 468750000000000000000000000
(.stop 191 t17928 t20760)
(.stop 191 t17929 t20760))))))
(.right true 163750000000000000000000000
(.stop 95 t17275 t20677)
(.right true 193437500000000000000000000
(.stop 127 t17275 t20679)
(.left true 406967773437500000000000000
(.left false 468750000000000000000000000
(.right false 557375000000000000000000000
(.stop 191 t17930 t20759)
(.stop 255 t17930 t20760))
(.right false 557375000000000000000000000
(.stop 191 t17931 t20759)
(.stop 191 t17931 t20760)))
(.left false 468750000000000000000000000
(.right false 557375000000000000000000000
(.stop 159 t17932 t20759)
(.stop 255 t17932 t20760))
(.right false 557375000000000000000000000
(.stop 159 t17933 t20759)
(.stop 191 t17933 t20760)))))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17274 t20681)
(.right true 193437500000000000000000000
(.stop 127 t17274 t20755)
(.left true 340522460937500000000000000
(.left false 468750000000000000000000000
(.stop 191 t17934 t20756)
(.stop 191 t17935 t20756))
(.left false 468750000000000000000000000
(.right false 643125000000000000000000000
(.stop 191 t17928 t20757)
(.stop 191 t17928 t20758))
(.stop 255 t17929 t20756)))))
(.right true 163750000000000000000000000
(.stop 95 t17275 t20681)
(.left true 406967773437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t17865 t20755)
(.left false 468750000000000000000000000
(.right false 643125000000000000000000000
(.stop 359 t17930 t20757)
(.right true 212734375000000000000000000
(.stop 95 t17930 t20785)
(.stop 255 t17930 t20786)))
(.right false 643125000000000000000000000
(.stop 255 t17931 t20757)
(.stop 255 t17931 t20758))))
(.right true 193437500000000000000000000
(.stop 95 t17866 t20755)
(.left false 468750000000000000000000000
(.right false 643125000000000000000000000
(.stop 255 t17932 t20757)
(.right true 212734375000000000000000000
(.stop 95 t17932 t20785)
(.stop 255 t17932 t20786)))
(.right false 643125000000000000000000000
(.stop 255 t17933 t20757)
(.stop 319 t17933 t20758))))))))))))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 375000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t17279 t20738)
(.stop 63 t17280 t20738))
(.stop 47 t17281 t20738))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 312500000000000000000000000
(.stop 63 t17279 t20644)
(.stop 95 t17280 t20644))
(.left false 312500000000000000000000000
(.stop 95 t17279 t20740)
(.left true 524433593750000000000000000
(.stop 95 t17292 t20740)
(.stop 63 t17293 t20740))))
(.stop 95 t17281 t20766)))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.stop 95 t20696 t20640)
(.left false 437500000000000000000000000
(.stop 63 t17284 t20641)
(.stop 95 t17285 t20641)))
(.left false 437500000000000000000000000
(.stop 47 t17288 t20738)
(.stop 63 t17289 t20738)))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 437500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17298 t20644)
(.stop 63 t17299 t20644))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17286 t20645)
(.stop 95 t17286 t20739))
(.stop 63 t17287 t20644)))
(.left false 437500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t17298 t20740)
(.stop 63 t17299 t20740))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17286 t20648)
(.right false 300125000000000000000000000
(.stop 95 t17286 t20650)
(.stop 127 t17286 t20651)))
(.stop 95 t17287 t20740))))
(.left false 437500000000000000000000000
(.stop 63 t17288 t20766)
(.right false 257250000000000000000000000
(.stop 63 t17289 t20644)
(.stop 63 t17289 t20740))))))
(.left false 375000000000000000000000000
(.left true 1070234375000000000000000000
(.stop 47 t17304 t20767)
(.stop 31 t17305 t20767))
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.stop 47 t17938 t20738)
(.stop 63 t17938 t20766))
(.stop 47 t17308 t20767))))
(.left true 823437500000000000000000000
(.left false 375000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.left false 312500000000000000000000000
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17294 t20743)
(.stop 63 t17295 t20743))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17294 t20666)
(.stop 95 t17294 t20667))
(.stop 63 t17295 t20665)))
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t17292 t20743)
(.stop 63 t17293 t20743))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17292 t20666)
(.left false 343750000000000000000000000
(.stop 95 t17939 t20667)
(.stop 127 t17940 t20667)))
(.stop 95 t17293 t20665))))
(.left false 312500000000000000000000000
(.stop 63 t17282 t20768)
(.stop 95 t17283 t20768)))
(.left true 614609375000000000000000000
(.left false 312500000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17294 t20677)
(.left false 281250000000000000000000000
(.stop 95 t17941 t20678)
(.left true 482905273437500000000000000
(.stop 95 t17945 t20678)
(.stop 95 t17946 t20678))))
(.right true 163750000000000000000000000
(.stop 63 t17294 t20681)
(.left false 281250000000000000000000000
(.left true 482905273437500000000000000
(.stop 255 t17943 t20682)
(.stop 95 t17944 t20682))
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 63 t17945 t20755)
(.right false 643125000000000000000000000
(.stop 95 t17945 t20757)
(.stop 127 t17945 t20758)))
(.stop 95 t17946 t20682)))))
(.right false 600250000000000000000000000
(.stop 95 t17295 t20675)
(.stop 95 t17295 t20676)))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17292 t20677)
(.left false 343750000000000000000000000
(.left true 482905273437500000000000000
(.stop 159 t17947 t20678)
(.stop 95 t17948 t20678))
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t17949 t20679)
(.stop 127 t17949 t20680))
(.stop 95 t17950 t20678))))
(.right true 163750000000000000000000000
(.stop 95 t17292 t20681)
(.left false 343750000000000000000000000
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t17947 t20755)
(.right false 643125000000000000000000000
(.stop 127 t17947 t20757)
(.stop 159 t17947 t20758)))
(.stop 127 t17948 t20682))
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t17949 t20755)
(.right false 643125000000000000000000000
(.stop 127 t17949 t20757)
(.right true 212734375000000000000000000
(.stop 95 t17949 t20785)
(.stop 191 t17949 t20786))))
(.right true 193437500000000000000000000
(.stop 95 t17950 t20755)
(.stop 127 t17950 t20756))))))
(.right false 600250000000000000000000000
(.stop 95 t17293 t20675)
(.left false 343750000000000000000000000
(.stop 95 t17951 t20676)
(.stop 127 t17952 t20676)))))
(.left false 312500000000000000000000000
(.stop 95 t17282 t20771)
(.left true 714277343750000000000000000
(.stop 95 t17296 t20771)
(.stop 47 t17297 t20771)))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.left false 437500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17298 t20663)
(.right false 385875000000000000000000000
(.stop 95 t17298 t20741)
(.stop 127 t17298 t20742)))
(.stop 95 t17299 t20743))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17286 t20663)
(.right true 193437500000000000000000000
(.stop 95 t17286 t20668)
(.right false 385875000000000000000000000
(.stop 95 t17286 t20672)
(.stop 127 t17286 t20673))))
(.stop 127 t17287 t20743)))
(.left false 437500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17298 t20666)
(.left false 406250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t20828 t20670)
(.stop 127 t20828 t20671))
(.right true 193437500000000000000000000
(.stop 95 t20829 t20670)
(.stop 255 t20829 t20671))))
(.stop 95 t17299 t20665))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17286 t20666)
(.right true 193437500000000000000000000
(.stop 95 t17286 t20670)
(.left true 482905273437500000000000000
(.right false 471625000000000000000000000
(.stop 127 t17967 t20689)
(.stop 159 t17967 t20690))
(.stop 127 t17959 t20671))))
(.right true 163750000000000000000000000
(.stop 95 t17287 t20666)
(.stop 127 t17287 t20667)))))
(.left false 437500000000000000000000000
(.right false 428750000000000000000000000
(.stop 63 t17288 t20743)
(.stop 63 t17288 t20665))
(.right false 428750000000000000000000000
(.stop 95 t17289 t20743)
(.stop 95 t17289 t20665))))
(.left true 614609375000000000000000000
(.left false 437500000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17298 t20677)
(.left false 406250000000000000000000000
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t17953 t20679)
(.right false 557375000000000000000000000
(.stop 127 t17953 t20759)
(.stop 127 t17953 t20760)))
(.stop 127 t17954 t20678))
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t17955 t20679)
(.right false 557375000000000000000000000
(.stop 127 t17955 t20759)
(.stop 159 t17955 t20760)))
(.stop 159 t17956 t20678))))
(.right true 163750000000000000000000000
(.stop 95 t17298 t20681)
(.left false 406250000000000000000000000
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t17953 t20755)
(.right false 643125000000000000000000000
(.stop 191 t17953 t20757)
(.right true 212734375000000000000000000
(.stop 95 t17953 t20785)
(.stop 255 t17953 t20786))))
(.right true 193437500000000000000000000
(.stop 95 t17954 t20755)
(.stop 191 t17954 t20756)))
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t17955 t20755)
(.right false 643125000000000000000000000
(.stop 255 t17955 t20757)
(.right true 212734375000000000000000000
(.stop 95 t17955 t20785)
(.left true 463031005859375000000000000
(.stop 191 t17962 t20786)
(.stop 159 t17963 t20786)))))
(.right true 193437500000000000000000000
(.stop 95 t17956 t20755)
(.right false 643125000000000000000000000
(.stop 127 t17956 t20757)
(.stop 159 t17956 t20758)))))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17299 t20677)
(.stop 159 t17299 t20678))
(.right true 163750000000000000000000000
(.stop 95 t17299 t20681)
(.left false 406250000000000000000000000
(.stop 127 t17964 t20682)
(.left true 568334960937500000000000000
(.stop 127 t17965 t20682)
(.stop 95 t17966 t20682))))))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17286 t20677)
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 95 t17967 t20679)
(.left false 468750000000000000000000000
(.right false 557375000000000000000000000
(.stop 127 t17957 t20759)
(.stop 159 t17957 t20760))
(.right false 557375000000000000000000000
(.stop 127 t17958 t20759)
(.stop 159 t17958 t20760))))
(.left false 468750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17968 t20679)
(.stop 127 t17968 t20680))
(.right true 193437500000000000000000000
(.stop 95 t17969 t20679)
(.stop 159 t17969 t20680)))))
(.right true 163750000000000000000000000
(.stop 95 t17286 t20681)
(.left true 482905273437500000000000000
(.left false 468750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17957 t20755)
(.right false 643125000000000000000000000
(.stop 255 t17957 t20757)
(.right true 212734375000000000000000000
(.stop 95 t17957 t20785)
(.stop 255 t17957 t20786))))
(.right true 193437500000000000000000000
(.stop 95 t17958 t20755)
(.right false 643125000000000000000000000
(.stop 191 t17958 t20757)
(.stop 255 t17958 t20758))))
(.left false 468750000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17968 t20755)
(.right false 643125000000000000000000000
(.stop 127 t17968 t20757)
(.stop 159 t17968 t20758)))
(.right true 193437500000000000000000000
(.stop 95 t17969 t20755)
(.right false 643125000000000000000000000
(.stop 127 t17969 t20757)
(.stop 159 t17969 t20758)))))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17287 t20677)
(.left true 568334960937500000000000000
(.stop 159 t17970 t20678)
(.stop 95 t17971 t20678)))
(.right true 163750000000000000000000000
(.stop 95 t17287 t20681)
(.left true 568334960937500000000000000
(.left false 468750000000000000000000000
(.stop 159 t17972 t20682)
(.stop 159 t17973 t20682))
(.stop 127 t17971 t20682))))))
(.left false 437500000000000000000000000
(.left true 714277343750000000000000000
(.stop 159 t17300 t20771)
(.stop 63 t17301 t20771))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.stop 95 t17290 t20675)
(.stop 95 t17290 t20676))
(.stop 95 t17291 t20771))))))
(.left false 375000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t17304 t20768)
(.stop 47 t17304 t20771))
(.stop 47 t17305 t20830))
(.left true 1070234375000000000000000000
(.right false 514500000000000000000000000
(.left false 437500000000000000000000000
(.stop 47 t17306 t20768)
(.stop 63 t17307 t20768))
(.left false 437500000000000000000000000
(.stop 47 t17306 t20771)
(.stop 63 t17307 t20771)))
(.right false 514500000000000000000000000
(.stop 47 t17308 t20768)
(.stop 47 t17308 t20771))))))))
(.left true 2873750000000000000000000000
(.left false 250000000000000000000000000
(.left true 2038437500000000000000000000
(.right false 343000000000000000000000000
(.stop 47 t17311 t20767)
(.left false 125000000000000000000000000
(.stop 31 t17312 t20830)
(.stop 31 t17313 t20830)))
(.stop 31 t17314 t20831))
(.left true 2038437500000000000000000000
(.left false 375000000000000000000000000
(.right false 343000000000000000000000000
(.stop 31 t17316 t20767)
(.stop 31 t17316 t20830))
(.right false 343000000000000000000000000
(.stop 31 t17317 t20767)
(.stop 47 t17317 t20830)))
(.left false 375000000000000000000000000
(.stop 23 t17318 t20831)
(.stop 23 t17319 t20831))))
(.left false 250000000000000000000000000
(.left true 3860937500000000000000000000
(.stop 23 t17320 t20831)
(.stop 15 t17321 t20831))
(.left true 3860937500000000000000000000
(.stop 23 t17322 t20831)
(.stop 15 t17323 t20831)))))
(.left true 1355000000000000000000000000
(.left false 750000000000000000000000000
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right false 85750000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17324 t20684)
(.right false 42875000000000000000000000
(.stop 95 t17324 t20832)
(.stop 95 t17324 t20833)))
(.right true 163750000000000000000000000
(.stop 95 t17324 t20642)
(.right false 128625000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17324 t20834)
(.stop 95 t17324 t20835))
(.right true 193437500000000000000000000
(.stop 95 t17324 t20836)
(.stop 127 t17324 t20837)))))
(.right false 85750000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17325 t20684)
(.left false 562500000000000000000000000
(.stop 95 t17979 t20685)
(.right false 42875000000000000000000000
(.stop 95 t17980 t20832)
(.stop 95 t17980 t20833))))
(.left false 562500000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17328 t20684)
(.stop 95 t17328 t20685))
(.right true 163750000000000000000000000
(.stop 95 t17330 t20684)
(.left true 372558593750000000000000000
(.stop 95 t17340 t20685)
(.stop 95 t17341 t20685)))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17325 t20642)
(.right false 128625000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t17979 t20652)
(.right true 193437500000000000000000000
(.stop 95 t17980 t20834)
(.stop 95 t17980 t20835)))
(.left false 562500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17979 t20836)
(.stop 95 t17979 t20837))
(.right true 193437500000000000000000000
(.stop 95 t17980 t20836)
(.stop 127 t17980 t20837)))))
(.right true 163750000000000000000000000
(.stop 95 t17326 t20642)
(.left false 562500000000000000000000000
(.right false 128625000000000000000000000
(.stop 95 t17328 t20652)
(.left true 372558593750000000000000000
(.stop 95 t17338 t20653)
(.stop 95 t17339 t20653)))
(.right false 128625000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t17340 t20652)
(.stop 95 t17341 t20652))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17340 t20836)
(.stop 95 t17340 t20837))
(.stop 127 t17341 t20653))))))))
(.right false 85750000000000000000000000
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17331 t20684)
(.right false 42875000000000000000000000
(.stop 95 t17331 t20832)
(.stop 95 t17331 t20833)))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17332 t20684)
(.right false 42875000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t17981 t20832)
(.stop 95 t17983 t20832))
(.left false 687500000000000000000000000
(.stop 95 t17981 t20833)
(.stop 159 t17983 t20833))))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17334 t20684)
(.left true 372558593750000000000000000
(.stop 127 t17985 t20685)
(.stop 95 t17344 t20685)))
(.right true 163750000000000000000000000
(.stop 95 t17335 t20684)
(.left true 372558593750000000000000000
(.right false 42875000000000000000000000
(.stop 95 t17986 t20832)
(.stop 95 t17986 t20833))
(.right false 42875000000000000000000000
(.stop 95 t17345 t20832)
(.stop 95 t17345 t20833)))))))
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17331 t20642)
(.right false 128625000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17331 t20834)
(.stop 95 t17331 t20835))
(.right true 193437500000000000000000000
(.stop 95 t17331 t20836)
(.stop 127 t17331 t20837))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17332 t20642)
(.right false 128625000000000000000000000
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17981 t20834)
(.stop 95 t17981 t20835))
(.right true 193437500000000000000000000
(.stop 95 t17983 t20834)
(.stop 127 t17983 t20835)))
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17981 t20836)
(.left true 258652343750000000000000000
(.stop 95 t17997 t20837)
(.stop 127 t17998 t20837)))
(.right true 193437500000000000000000000
(.stop 95 t17983 t20836)
(.left true 258652343750000000000000000
(.stop 95 t17989 t20837)
(.stop 127 t17990 t20837))))))
(.right true 163750000000000000000000000
(.stop 127 t17333 t20642)
(.right false 128625000000000000000000000
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t17985 t20652)
(.stop 127 t17344 t20652))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17986 t20834)
(.stop 95 t17986 t20835))
(.right true 193437500000000000000000000
(.stop 95 t17345 t20834)
(.stop 95 t17345 t20835))))
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17985 t20836)
(.stop 127 t17985 t20837))
(.right true 193437500000000000000000000
(.stop 95 t17344 t20836)
(.stop 95 t17344 t20837)))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17986 t20836)
(.stop 159 t17986 t20837))
(.right true 193437500000000000000000000
(.stop 95 t17345 t20836)
(.stop 159 t17345 t20837))))))))))
(.left false 625000000000000000000000000
(.right false 257250000000000000000000000
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17324 t20654)
(.right true 193437500000000000000000000
(.stop 95 t17324 t20772)
(.left false 562500000000000000000000000
(.stop 127 t17991 t20773)
(.stop 127 t17992 t20773))))
(.right true 163750000000000000000000000
(.stop 95 t17324 t20655)
(.right true 193437500000000000000000000
(.stop 95 t17324 t20657)
(.left false 562500000000000000000000000
(.stop 159 t17991 t20658)
(.stop 159 t17992 t20658)))))
(.left true 310859375000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17325 t20654)
(.left false 562500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17979 t20772)
(.left true 258652343750000000000000000
(.stop 127 t17995 t20773)
(.stop 127 t17996 t20773)))
(.right true 193437500000000000000000000
(.stop 95 t17980 t20772)
(.left true 258652343750000000000000000
(.stop 127 t17993 t20773)
(.stop 127 t17994 t20773)))))
(.right true 163750000000000000000000000
(.stop 95 t17325 t20655)
(.left false 562500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17979 t20657)
(.left true 258652343750000000000000000
(.stop 127 t17995 t20658)
(.stop 159 t17996 t20658)))
(.right true 193437500000000000000000000
(.stop 95 t17980 t20657)
(.left true 258652343750000000000000000
(.stop 159 t17993 t20658)
(.right true 212734375000000000000000000
(.stop 95 t17994 t20838)
(.stop 127 t17994 t20839)))))))
(.right false 214375000000000000000000000
(.left false 562500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17328 t20654)
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17338 t20772)
(.stop 95 t17338 t20773))
(.stop 127 t17339 t20646)))
(.right true 163750000000000000000000000
(.stop 95 t17330 t20654)
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17340 t20772)
(.stop 127 t17340 t20773))
(.right true 193437500000000000000000000
(.stop 95 t17341 t20772)
(.stop 127 t17341 t20773)))))
(.left false 562500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17328 t20655)
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17338 t20657)
(.stop 127 t17338 t20658))
(.right true 193437500000000000000000000
(.stop 95 t17339 t20657)
(.stop 127 t17339 t20658))))
(.right true 163750000000000000000000000
(.stop 95 t17330 t20655)
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17340 t20657)
(.left false 593750000000000000000000000
(.stop 127 t20840 t20658)
(.stop 127 t20841 t20658)))
(.right true 193437500000000000000000000
(.stop 95 t17341 t20657)
(.stop 159 t17341 t20658))))))))
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17324 t20648)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17324 t20659)
(.left false 562500000000000000000000000
(.left true 158984375000000000000000000
(.stop 127 t18015 t20660)
(.stop 159 t18016 t20660))
(.left true 158984375000000000000000000
(.stop 127 t20842 t20660)
(.stop 159 t18024 t20660))))
(.right true 193437500000000000000000000
(.stop 95 t17324 t20661)
(.left false 562500000000000000000000000
(.left true 158984375000000000000000000
(.stop 127 t18015 t20662)
(.stop 191 t18016 t20662))
(.left true 158984375000000000000000000
(.stop 127 t20842 t20662)
(.stop 255 t18024 t20662))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17325 t20648)
(.right false 300125000000000000000000000
(.left false 562500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17979 t20659)
(.left true 258652343750000000000000000
(.stop 159 t17995 t20660)
(.stop 255 t17996 t20660)))
(.right true 193437500000000000000000000
(.stop 95 t17980 t20659)
(.left true 258652343750000000000000000
(.stop 191 t17993 t20660)
(.right true 212734375000000000000000000
(.stop 95 t17994 t20843)
(.stop 159 t17994 t20844)))))
(.left false 562500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17979 t20661)
(.left true 258652343750000000000000000
(.stop 191 t17995 t20662)
(.right true 212734375000000000000000000
(.stop 95 t17996 t20845)
(.stop 159 t17996 t20846))))
(.right true 193437500000000000000000000
(.stop 95 t17980 t20661)
(.left true 258652343750000000000000000
(.stop 255 t17993 t20662)
(.right true 212734375000000000000000000
(.stop 95 t17994 t20845)
(.stop 191 t17994 t20846)))))))
(.right true 163750000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t17328 t20648)
(.stop 127 t17330 t20648))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17338 t20659)
(.stop 191 t17338 t20660))
(.right true 193437500000000000000000000
(.stop 95 t17338 t20661)
(.left false 531250000000000000000000000
(.stop 159 t20847 t20662)
(.stop 159 t20848 t20662))))
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17339 t20659)
(.stop 159 t17339 t20660))
(.right true 193437500000000000000000000
(.stop 95 t17339 t20661)
(.stop 191 t17339 t20662))))
(.right false 300125000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17340 t20659)
(.right true 212734375000000000000000000
(.stop 95 t17340 t20843)
(.stop 159 t17340 t20844)))
(.right true 193437500000000000000000000
(.stop 95 t17341 t20659)
(.left true 406967773437500000000000000
(.stop 159 t18021 t20660)
(.stop 127 t18022 t20660))))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17340 t20661)
(.left true 340522460937500000000000000
(.stop 191 t20849 t20662)
(.stop 191 t20850 t20662)))
(.right true 193437500000000000000000000
(.stop 95 t17341 t20661)
(.left true 406967773437500000000000000
(.stop 159 t18021 t20662)
(.stop 127 t18022 t20662))))))))))
(.right false 257250000000000000000000000
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17331 t20654)
(.right true 193437500000000000000000000
(.stop 95 t17331 t20772)
(.left false 687500000000000000000000000
(.stop 127 t18007 t20773)
(.stop 127 t18008 t20773))))
(.right true 163750000000000000000000000
(.stop 95 t17331 t20655)
(.right true 193437500000000000000000000
(.stop 95 t17331 t20657)
(.left false 687500000000000000000000000
(.stop 191 t18007 t20658)
(.stop 159 t18008 t20658)))))
(.left true 310859375000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17332 t20654)
(.right true 193437500000000000000000000
(.stop 95 t17332 t20772)
(.left false 687500000000000000000000000
(.left true 258652343750000000000000000
(.stop 127 t17997 t20773)
(.stop 191 t17998 t20773))
(.left true 258652343750000000000000000
(.stop 127 t17989 t20773)
(.right true 212734375000000000000000000
(.stop 95 t17990 t20851)
(.stop 127 t17990 t20852))))))
(.right true 163750000000000000000000000
(.stop 95 t17332 t20655)
(.right true 193437500000000000000000000
(.stop 95 t17332 t20657)
(.left false 687500000000000000000000000
(.left true 258652343750000000000000000
(.stop 159 t17997 t20658)
(.right true 212734375000000000000000000
(.stop 95 t17998 t20838)
(.stop 159 t17998 t20839)))
(.left true 258652343750000000000000000
(.stop 159 t17989 t20658)
(.right true 212734375000000000000000000
(.stop 95 t17990 t20838)
(.stop 159 t17990 t20839)))))))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17333 t20654)
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17985 t20772)
(.stop 191 t17985 t20773))
(.right true 193437500000000000000000000
(.stop 95 t17344 t20772)
(.left false 656250000000000000000000000
(.stop 127 t20853 t20773)
(.stop 127 t20854 t20773))))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17986 t20772)
(.right true 212734375000000000000000000
(.stop 95 t17986 t20851)
(.stop 127 t17986 t20852)))
(.right true 193437500000000000000000000
(.stop 95 t17345 t20772)
(.left false 718750000000000000000000000
(.stop 127 t18001 t20773)
(.stop 159 t18002 t20773))))))
(.right true 163750000000000000000000000
(.stop 127 t17333 t20655)
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17985 t20657)
(.right true 212734375000000000000000000
(.stop 95 t17985 t20838)
(.stop 159 t17985 t20839)))
(.right true 193437500000000000000000000
(.stop 95 t17344 t20657)
(.left true 406967773437500000000000000
(.stop 159 t18011 t20658)
(.stop 127 t18012 t20658))))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17986 t20657)
(.right true 212734375000000000000000000
(.stop 95 t17986 t20838)
(.stop 159 t17986 t20839)))
(.right true 193437500000000000000000000
(.stop 95 t17345 t20657)
(.left true 406967773437500000000000000
(.stop 191 t18005 t20658)
(.stop 159 t18006 t20658)))))))))
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17331 t20648)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17331 t20659)
(.left false 687500000000000000000000000
(.left true 158984375000000000000000000
(.stop 127 t20855 t20660)
(.stop 191 t20856 t20660))
(.stop 319 t18008 t20660)))
(.right true 193437500000000000000000000
(.stop 95 t17331 t20661)
(.left false 687500000000000000000000000
(.left true 158984375000000000000000000
(.stop 159 t20855 t20662)
(.stop 255 t20856 t20662))
(.left true 158984375000000000000000000
(.stop 159 t20857 t20662)
(.stop 191 t20858 t20662))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17332 t20648)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17332 t20659)
(.left false 687500000000000000000000000
(.left true 258652343750000000000000000
(.stop 191 t17997 t20660)
(.right true 212734375000000000000000000
(.stop 95 t17998 t20843)
(.stop 159 t17998 t20844)))
(.left true 258652343750000000000000000
(.stop 191 t17989 t20660)
(.right true 212734375000000000000000000
(.stop 95 t17990 t20843)
(.stop 191 t17990 t20844)))))
(.right true 193437500000000000000000000
(.stop 127 t17332 t20661)
(.left false 687500000000000000000000000
(.left true 258652343750000000000000000
(.stop 255 t17997 t20662)
(.right true 212734375000000000000000000
(.stop 95 t17998 t20845)
(.stop 191 t17998 t20846)))
(.left true 258652343750000000000000000
(.stop 255 t17989 t20662)
(.right true 212734375000000000000000000
(.stop 95 t17990 t20845)
(.stop 191 t17990 t20846)))))))
(.right true 163750000000000000000000000
(.left false 687500000000000000000000000
(.stop 127 t17334 t20648)
(.stop 127 t17335 t20648))
(.right false 300125000000000000000000000
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17985 t20659)
(.right true 212734375000000000000000000
(.stop 95 t17985 t20843)
(.stop 191 t17985 t20844)))
(.right true 193437500000000000000000000
(.stop 95 t17344 t20659)
(.left true 406967773437500000000000000
(.stop 191 t18011 t20660)
(.stop 159 t18012 t20660))))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17986 t20659)
(.right true 212734375000000000000000000
(.stop 95 t17986 t20843)
(.stop 191 t17986 t20844)))
(.right true 193437500000000000000000000
(.stop 95 t17345 t20659)
(.left true 406967773437500000000000000
(.stop 255 t18005 t20660)
(.stop 159 t18006 t20660)))))
(.left false 687500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17985 t20661)
(.right true 212734375000000000000000000
(.stop 95 t17985 t20845)
(.stop 191 t17985 t20846)))
(.right true 193437500000000000000000000
(.stop 95 t17344 t20661)
(.left true 406967773437500000000000000
(.stop 191 t18011 t20662)
(.stop 159 t18012 t20662))))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17986 t20661)
(.right true 212734375000000000000000000
(.stop 127 t17986 t20845)
(.stop 191 t17986 t20846)))
(.right true 193437500000000000000000000
(.stop 95 t17345 t20661)
(.left true 406967773437500000000000000
(.stop 191 t18005 t20662)
(.stop 159 t18006 t20662))))))))))))
(.right false 514500000000000000000000000
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17324 t20663)
(.right true 193437500000000000000000000
(.stop 127 t17324 t20668)
(.right false 385875000000000000000000000
(.left false 562500000000000000000000000
(.left true 158984375000000000000000000
(.stop 159 t18015 t20672)
(.stop 255 t18016 t20672))
(.left true 158984375000000000000000000
(.stop 159 t20842 t20672)
(.stop 255 t18024 t20672)))
(.left false 562500000000000000000000000
(.left true 158984375000000000000000000
(.stop 159 t18015 t20673)
(.stop 255 t18016 t20673))
(.left true 158984375000000000000000000
(.stop 159 t20842 t20673)
(.stop 191 t18024 t20673))))))
(.right true 163750000000000000000000000
(.stop 95 t17324 t20666)
(.right true 193437500000000000000000000
(.stop 127 t17324 t20670)
(.left false 562500000000000000000000000
(.left true 158984375000000000000000000
(.stop 191 t18015 t20671)
(.right false 471625000000000000000000000
(.stop 191 t18016 t20689)
(.stop 159 t18016 t20690)))
(.right false 471625000000000000000000000
(.stop 255 t17992 t20689)
(.stop 191 t17992 t20690))))))
(.right false 428750000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17325 t20663)
(.left false 562500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17979 t20668)
(.right false 385875000000000000000000000
(.left true 258652343750000000000000000
(.stop 255 t17995 t20672)
(.right true 212734375000000000000000000
(.stop 95 t17996 t20859)
(.stop 191 t17996 t20860)))
(.left true 258652343750000000000000000
(.stop 191 t17995 t20673)
(.right true 212734375000000000000000000
(.stop 127 t17996 t20861)
(.stop 191 t17996 t20862)))))
(.right true 193437500000000000000000000
(.stop 127 t17980 t20668)
(.right false 385875000000000000000000000
(.left true 258652343750000000000000000
(.stop 255 t17993 t20672)
(.right true 212734375000000000000000000
(.stop 95 t17994 t20859)
(.stop 191 t17994 t20860)))
(.left true 258652343750000000000000000
(.stop 191 t17993 t20673)
(.stop 255 t17994 t20673))))))
(.left false 562500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17328 t20663)
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17338 t20668)
(.right false 385875000000000000000000000
(.left true 340522460937500000000000000
(.stop 191 t18017 t20672)
(.stop 159 t18018 t20672))
(.left true 340522460937500000000000000
(.stop 191 t18017 t20673)
(.stop 191 t18018 t20673))))
(.right true 193437500000000000000000000
(.stop 95 t17339 t20668)
(.right false 385875000000000000000000000
(.stop 255 t17339 t20672)
(.left true 406967773437500000000000000
(.stop 159 t18019 t20673)
(.stop 159 t18020 t20673))))))
(.right true 163750000000000000000000000
(.stop 127 t17330 t20663)
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17340 t20668)
(.right false 385875000000000000000000000
(.left true 340522460937500000000000000
(.stop 191 t20849 t20672)
(.stop 191 t20850 t20672))
(.left true 340522460937500000000000000
(.stop 191 t20849 t20673)
(.stop 191 t20850 t20673))))
(.right true 193437500000000000000000000
(.stop 127 t17341 t20668)
(.right false 385875000000000000000000000
(.left true 406967773437500000000000000
(.stop 159 t18021 t20672)
(.stop 159 t18022 t20672))
(.left true 406967773437500000000000000
(.stop 191 t18021 t20673)
(.stop 159 t18022 t20673))))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17325 t20666)
(.left false 562500000000000000000000000
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17995 t20670)
(.right false 471625000000000000000000000
(.stop 191 t17995 t20689)
(.stop 159 t17995 t20690)))
(.right true 193437500000000000000000000
(.stop 95 t17996 t20670)
(.right false 471625000000000000000000000
(.stop 255 t17996 t20689)
(.stop 255 t17996 t20690))))
(.right true 193437500000000000000000000
(.stop 127 t17980 t20670)
(.left true 258652343750000000000000000
(.right false 471625000000000000000000000
(.stop 159 t17993 t20689)
(.stop 159 t17993 t20690))
(.right false 471625000000000000000000000
(.stop 191 t17994 t20689)
(.stop 191 t17994 t20690))))))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17338 t20666)
(.right true 193437500000000000000000000
(.stop 127 t17338 t20670)
(.right false 471625000000000000000000000
(.left true 340522460937500000000000000
(.stop 191 t18017 t20689)
(.stop 191 t18018 t20689))
(.left true 340522460937500000000000000
(.stop 191 t18017 t20690)
(.stop 255 t18018 t20690)))))
(.right true 163750000000000000000000000
(.stop 95 t17339 t20666)
(.right true 193437500000000000000000000
(.stop 127 t17339 t20670)
(.right false 471625000000000000000000000
(.left true 406967773437500000000000000
(.stop 191 t18019 t20689)
(.stop 191 t18020 t20689))
(.left true 406967773437500000000000000
(.stop 255 t18019 t20690)
(.stop 255 t18020 t20690))))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17340 t20666)
(.right true 193437500000000000000000000
(.stop 127 t17340 t20670)
(.right false 471625000000000000000000000
(.stop 319 t17340 t20689)
(.stop 255 t17340 t20690))))
(.right true 163750000000000000000000000
(.stop 95 t17341 t20666)
(.right true 193437500000000000000000000
(.stop 127 t17341 t20670)
(.right false 471625000000000000000000000
(.stop 319 t17341 t20689)
(.left true 406967773437500000000000000
(.stop 191 t18021 t20690)
(.stop 159 t18022 t20690))))))))))
(.left true 215937500000000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17331 t20663)
(.right true 193437500000000000000000000
(.stop 127 t17331 t20668)
(.right false 385875000000000000000000000
(.left false 687500000000000000000000000
(.left true 158984375000000000000000000
(.stop 159 t20855 t20672)
(.stop 255 t20856 t20672))
(.stop 319 t18008 t20672))
(.left false 687500000000000000000000000
(.stop 255 t18007 t20673)
(.stop 255 t18008 t20673)))))
(.right true 163750000000000000000000000
(.stop 95 t17331 t20666)
(.right true 193437500000000000000000000
(.stop 127 t17331 t20670)
(.right false 471625000000000000000000000
(.left true 158984375000000000000000000
(.stop 159 t18033 t20689)
(.stop 319 t18034 t20689))
(.stop 319 t17331 t20690)))))
(.right false 428750000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17332 t20663)
(.right true 193437500000000000000000000
(.stop 159 t17332 t20668)
(.right false 385875000000000000000000000
(.left false 687500000000000000000000000
(.left true 258652343750000000000000000
(.stop 191 t17997 t20672)
(.right true 212734375000000000000000000
(.stop 127 t17998 t20859)
(.stop 191 t17998 t20860)))
(.left true 258652343750000000000000000
(.stop 191 t17989 t20672)
(.stop 255 t17990 t20672)))
(.left false 687500000000000000000000000
(.left true 258652343750000000000000000
(.stop 191 t17997 t20673)
(.stop 191 t17998 t20673))
(.left true 258652343750000000000000000
(.stop 159 t17989 t20673)
(.stop 191 t17990 t20673))))))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t17342 t20663)
(.stop 127 t17343 t20663))
(.left true 372558593750000000000000000
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17985 t20668)
(.right false 385875000000000000000000000
(.right true 212734375000000000000000000
(.stop 127 t17985 t20859)
(.stop 191 t17985 t20860))
(.stop 255 t17985 t20673)))
(.right true 193437500000000000000000000
(.stop 127 t17986 t20668)
(.right false 385875000000000000000000000
(.stop 319 t17986 t20672)
(.stop 191 t17986 t20673))))
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17344 t20668)
(.right false 385875000000000000000000000
(.left true 406967773437500000000000000
(.stop 191 t18011 t20672)
(.stop 159 t18012 t20672))
(.stop 255 t17344 t20673)))
(.right true 193437500000000000000000000
(.stop 127 t17345 t20668)
(.right false 385875000000000000000000000
(.stop 255 t17345 t20672)
(.stop 191 t17345 t20673)))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17332 t20666)
(.right true 193437500000000000000000000
(.stop 159 t17332 t20670)
(.left false 687500000000000000000000000
(.left true 258652343750000000000000000
(.stop 255 t17997 t20671)
(.right false 471625000000000000000000000
(.stop 191 t17998 t20689)
(.stop 159 t17998 t20690)))
(.left true 258652343750000000000000000
(.stop 255 t17989 t20671)
(.stop 255 t17990 t20671)))))
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t17342 t20666)
(.stop 159 t17343 t20666))
(.left true 372558593750000000000000000
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17985 t20670)
(.right false 471625000000000000000000000
(.stop 191 t17985 t20689)
(.stop 191 t17985 t20690)))
(.right true 193437500000000000000000000
(.stop 127 t17986 t20670)
(.right false 471625000000000000000000000
(.stop 159 t17986 t20689)
(.stop 159 t17986 t20690))))
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17344 t20670)
(.right false 471625000000000000000000000
(.stop 191 t17344 t20689)
(.stop 191 t17344 t20690)))
(.right true 193437500000000000000000000
(.stop 127 t17345 t20670)
(.right false 471625000000000000000000000
(.stop 191 t17345 t20689)
(.stop 159 t17345 t20690))))))))))
(.left false 625000000000000000000000000
(.left true 215937500000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17324 t20677)
(.right true 193437500000000000000000000
(.stop 127 t17324 t20679)
(.left false 562500000000000000000000000
(.left true 158984375000000000000000000
(.stop 159 t18015 t20680)
(.stop 191 t18016 t20680))
(.stop 255 t17992 t20680))))
(.right true 163750000000000000000000000
(.stop 95 t17324 t20681)
(.left true 158984375000000000000000000
(.stop 191 t18023 t20682)
(.left false 562500000000000000000000000
(.stop 191 t18016 t20682)
(.stop 191 t18024 t20682)))))
(.left true 310859375000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17325 t20677)
(.left false 562500000000000000000000000
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17995 t20679)
(.stop 191 t17995 t20680))
(.right true 193437500000000000000000000
(.stop 127 t17996 t20679)
(.right false 557375000000000000000000000
(.stop 191 t17996 t20759)
(.stop 191 t17996 t20760))))
(.left true 258652343750000000000000000
(.stop 319 t17993 t20678)
(.right true 193437500000000000000000000
(.stop 127 t17994 t20679)
(.stop 191 t17994 t20680)))))
(.left false 562500000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17979 t20681)
(.left true 258652343750000000000000000
(.stop 191 t17995 t20682)
(.right true 193437500000000000000000000
(.stop 127 t17996 t20755)
(.stop 191 t17996 t20756))))
(.right true 163750000000000000000000000
(.stop 95 t17980 t20681)
(.left true 258652343750000000000000000
(.stop 159 t17993 t20682)
(.stop 255 t17994 t20682)))))
(.right false 600250000000000000000000000
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17338 t20677)
(.right true 193437500000000000000000000
(.stop 127 t17338 t20679)
(.right false 557375000000000000000000000
(.left true 340522460937500000000000000
(.stop 191 t18017 t20759)
(.stop 255 t18018 t20759))
(.left true 340522460937500000000000000
(.stop 159 t18017 t20760)
(.stop 255 t18018 t20760)))))
(.right true 163750000000000000000000000
(.stop 95 t17339 t20677)
(.right true 193437500000000000000000000
(.stop 127 t17339 t20679)
(.left true 406967773437500000000000000
(.right false 557375000000000000000000000
(.stop 319 t18019 t20759)
(.stop 359 t18019 t20760))
(.right false 557375000000000000000000000
(.stop 319 t18020 t20759)
(.left false 531250000000000000000000000
(.stop 191 t18027 t20760)
(.stop 159 t18028 t20760)))))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17340 t20677)
(.right true 193437500000000000000000000
(.stop 127 t17340 t20679)
(.right false 557375000000000000000000000
(.stop 255 t17340 t20759)
(.stop 191 t17340 t20760))))
(.right true 163750000000000000000000000
(.stop 127 t17341 t20677)
(.right true 193437500000000000000000000
(.stop 127 t17341 t20679)
(.left true 406967773437500000000000000
(.right false 557375000000000000000000000
(.stop 191 t18021 t20759)
(.stop 191 t18021 t20760))
(.right false 557375000000000000000000000
(.stop 191 t18022 t20759)
(.stop 191 t18022 t20760)))))))
(.left false 562500000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17338 t20681)
(.right true 193437500000000000000000000
(.stop 127 t17338 t20755)
(.left true 340522460937500000000000000
(.stop 191 t18017 t20756)
(.left false 531250000000000000000000000
(.stop 191 t18029 t20756)
(.stop 159 t18030 t20756)))))
(.right true 163750000000000000000000000
(.stop 95 t17339 t20681)
(.right true 193437500000000000000000000
(.stop 127 t17339 t20755)
(.left true 406967773437500000000000000
(.left false 531250000000000000000000000
(.stop 319 t18025 t20756)
(.stop 191 t18026 t20756))
(.left false 531250000000000000000000000
(.right false 643125000000000000000000000
(.stop 191 t18027 t20757)
(.stop 255 t18027 t20758))
(.stop 255 t18028 t20756))))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17340 t20681)
(.right true 193437500000000000000000000
(.stop 127 t17340 t20755)
(.stop 319 t17340 t20756)))
(.right true 163750000000000000000000000
(.stop 127 t17341 t20681)
(.right true 193437500000000000000000000
(.stop 127 t17341 t20755)
(.left true 406967773437500000000000000
(.stop 255 t18021 t20756)
(.left false 593750000000000000000000000
(.stop 191 t18031 t20756)
(.stop 159 t18032 t20756))))))))))
(.left true 215937500000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17331 t20677)
(.right true 193437500000000000000000000
(.stop 127 t17331 t20679)
(.left true 158984375000000000000000000
(.stop 159 t18033 t20680)
(.stop 255 t18034 t20680))))
(.right true 163750000000000000000000000
(.stop 95 t17331 t20681)
(.right true 193437500000000000000000000
(.stop 127 t17331 t20755)
(.stop 191 t17331 t20756))))
(.left true 310859375000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17332 t20677)
(.left true 258652343750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18035 t20679)
(.stop 255 t18035 t20680))
(.right true 193437500000000000000000000
(.stop 127 t20863 t20679)
(.left false 687500000000000000000000000
(.stop 191 t17998 t20680)
(.stop 159 t17990 t20680)))))
(.right true 163750000000000000000000000
(.stop 127 t17332 t20681)
(.left true 258652343750000000000000000
(.stop 255 t18035 t20682)
(.left false 687500000000000000000000000
(.stop 191 t17998 t20682)
(.stop 159 t17990 t20682)))))
(.right false 600250000000000000000000000
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17342 t20677)
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17985 t20679)
(.stop 255 t17985 t20680))
(.right true 193437500000000000000000000
(.stop 127 t17986 t20679)
(.stop 191 t17986 t20680))))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17344 t20677)
(.right true 193437500000000000000000000
(.stop 127 t17344 t20679)
(.left true 406967773437500000000000000
(.stop 191 t18011 t20680)
(.stop 191 t18012 t20680))))
(.right true 163750000000000000000000000
(.stop 127 t17345 t20677)
(.right true 193437500000000000000000000
(.stop 127 t17345 t20679)
(.stop 255 t17345 t20680)))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17342 t20681)
(.left false 687500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17985 t20755)
(.stop 191 t17985 t20756))
(.stop 191 t17986 t20682)))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17344 t20681)
(.right true 193437500000000000000000000
(.stop 127 t17344 t20755)
(.left true 406967773437500000000000000
(.stop 159 t18011 t20756)
(.stop 191 t18012 t20756))))
(.right true 163750000000000000000000000
(.stop 127 t17345 t20681)
(.right true 193437500000000000000000000
(.stop 127 t17345 t20755)
(.stop 191 t17345 t20756)))))))))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 625000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t17348 t20640)
(.left true 524433593750000000000000000
(.stop 95 t17350 t20640)
(.stop 63 t17351 t20640)))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17355 t20641)
(.stop 63 t17356 t20641))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17350 t20642)
(.stop 127 t17350 t20643))
(.stop 95 t17351 t20641))))
(.left false 562500000000000000000000000
(.stop 95 t17352 t20738)
(.right false 85750000000000000000000000
(.stop 63 t20708 t20640)
(.stop 95 t20708 t20641))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17355 t20645)
(.right false 214375000000000000000000000
(.stop 95 t17355 t20646)
(.stop 95 t17355 t20647)))
(.stop 95 t17356 t20644))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17350 t20645)
(.right false 214375000000000000000000000
(.stop 95 t17350 t20646)
(.stop 159 t17350 t20647)))
(.right true 163750000000000000000000000
(.stop 95 t17351 t20645)
(.stop 95 t17351 t20739))))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17355 t20648)
(.right false 300125000000000000000000000
(.stop 127 t17355 t20650)
(.stop 159 t17355 t20651)))
(.stop 127 t17356 t20740))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17350 t20648)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17350 t20659)
(.stop 127 t17350 t20660))
(.right true 193437500000000000000000000
(.stop 95 t17350 t20661)
(.stop 127 t17350 t20662))))
(.right true 163750000000000000000000000
(.stop 95 t17351 t20648)
(.stop 127 t17351 t20649)))))
(.right false 257250000000000000000000000
(.left false 562500000000000000000000000
(.stop 95 t17352 t20644)
(.left true 714277343750000000000000000
(.stop 95 t17353 t20644)
(.stop 63 t17354 t20644)))
(.left false 562500000000000000000000000
(.stop 95 t17352 t20740)
(.left true 714277343750000000000000000
(.stop 95 t17353 t20740)
(.stop 63 t17354 t20740))))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t17359 t20640)
(.stop 95 t17360 t20640))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17361 t20684)
(.stop 95 t17361 t20685))
(.stop 95 t17362 t20640)))
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17359 t20642)
(.right false 128625000000000000000000000
(.stop 95 t17359 t20652)
(.stop 127 t17359 t20653)))
(.stop 127 t17360 t20641))
(.right true 163750000000000000000000000
(.stop 95 t20710 t20642)
(.left true 524433593750000000000000000
(.right false 128625000000000000000000000
(.stop 127 t17361 t20652)
(.right true 193437500000000000000000000
(.stop 95 t17361 t20836)
(.stop 95 t17361 t20837)))
(.stop 127 t17362 t20643)))))
(.right false 85750000000000000000000000
(.left false 687500000000000000000000000
(.stop 95 t20864 t20640)
(.left true 714277343750000000000000000
(.stop 95 t17367 t20640)
(.stop 63 t17370 t20640)))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t17365 t20641)
(.stop 63 t17366 t20641))
(.left true 714277343750000000000000000
(.stop 95 t17367 t20641)
(.stop 95 t17370 t20641)))))
(.left true 614609375000000000000000000
(.right false 257250000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17359 t20654)
(.right true 193437500000000000000000000
(.stop 95 t17359 t20772)
(.stop 95 t17359 t20773)))
(.right true 163750000000000000000000000
(.stop 95 t17359 t20655)
(.right true 193437500000000000000000000
(.stop 95 t17359 t20657)
(.stop 127 t17359 t20658))))
(.right true 163750000000000000000000000
(.stop 95 t17360 t20645)
(.right false 214375000000000000000000000
(.stop 95 t17360 t20646)
(.stop 95 t17360 t20647))))
(.right false 214375000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17361 t20654)
(.right true 193437500000000000000000000
(.stop 95 t17361 t20772)
(.stop 127 t17361 t20773)))
(.right true 163750000000000000000000000
(.stop 95 t17362 t20654)
(.stop 95 t17362 t20646)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17361 t20655)
(.right true 193437500000000000000000000
(.stop 95 t17361 t20657)
(.stop 159 t17361 t20658)))
(.right true 163750000000000000000000000
(.stop 95 t17362 t20655)
(.stop 127 t17362 t20647)))))
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17359 t20648)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17359 t20659)
(.stop 127 t17359 t20660))
(.right true 193437500000000000000000000
(.stop 95 t17359 t20661)
(.stop 159 t17359 t20662))))
(.right true 163750000000000000000000000
(.stop 95 t17360 t20648)
(.right false 300125000000000000000000000
(.stop 95 t17360 t20650)
(.stop 127 t17360 t20651))))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17361 t20648)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17361 t20659)
(.stop 159 t17361 t20660))
(.right true 193437500000000000000000000
(.stop 95 t17361 t20661)
(.stop 159 t17361 t20662))))
(.right true 163750000000000000000000000
(.stop 95 t17362 t20648)
(.right false 300125000000000000000000000
(.stop 127 t17362 t20650)
(.stop 127 t17362 t20651))))))
(.right false 257250000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t17365 t20644)
(.stop 95 t17366 t20644))
(.left true 714277343750000000000000000
(.stop 191 t17367 t20644)
(.stop 95 t17370 t20644)))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t17365 t20740)
(.stop 95 t17366 t20740))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17367 t20648)
(.stop 95 t17367 t20649))
(.stop 95 t17370 t20740)))))))
(.left false 625000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 562500000000000000000000000
(.stop 47 t17443 t20738)
(.stop 63 t17444 t20738))
(.left false 562500000000000000000000000
(.stop 63 t17443 t20766)
(.right false 257250000000000000000000000
(.stop 63 t17444 t20644)
(.stop 63 t17444 t20740))))
(.stop 47 t17447 t20767))
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t20716 t20738)
(.left true 942089843750000000000000000
(.stop 63 t17452 t20738)
(.stop 47 t17453 t20738)))
(.right false 257250000000000000000000000
(.left false 687500000000000000000000000
(.stop 63 t20716 t20644)
(.left true 942089843750000000000000000
(.stop 63 t17452 t20644)
(.stop 47 t17453 t20644)))
(.left false 687500000000000000000000000
(.stop 95 t20716 t20740)
(.left true 942089843750000000000000000
(.stop 63 t17452 t20740)
(.stop 47 t17453 t20740)))))
(.right false 171500000000000000000000000
(.stop 47 t18040 t20738)
(.stop 63 t18040 t20766)))))
(.left true 823437500000000000000000000
(.left false 625000000000000000000000000
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17355 t20663)
(.right true 193437500000000000000000000
(.stop 95 t17355 t20668)
(.right false 385875000000000000000000000
(.stop 127 t17355 t20672)
(.stop 159 t17355 t20673))))
(.right true 163750000000000000000000000
(.stop 95 t17356 t20663)
(.stop 127 t17356 t20664)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17350 t20663)
(.right true 193437500000000000000000000
(.stop 95 t17350 t20668)
(.right false 385875000000000000000000000
(.stop 159 t17350 t20672)
(.stop 159 t17350 t20673))))
(.right true 163750000000000000000000000
(.stop 95 t17351 t20663)
(.stop 191 t17351 t20664))))
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17355 t20666)
(.right true 193437500000000000000000000
(.stop 95 t17355 t20670)
(.left true 482905273437500000000000000
(.right false 471625000000000000000000000
(.stop 159 t18041 t20689)
(.stop 159 t18041 t20690))
(.stop 159 t18042 t20671))))
(.right true 163750000000000000000000000
(.stop 95 t17356 t20666)
(.left true 568334960937500000000000000
(.stop 127 t17399 t20667)
(.stop 95 t17400 t20667))))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17350 t20666)
(.right true 193437500000000000000000000
(.stop 127 t17350 t20670)
(.right false 471625000000000000000000000
(.stop 255 t17350 t20689)
(.left true 482905273437500000000000000
(.stop 159 t18043 t20690)
(.stop 127 t18044 t20690)))))
(.right true 163750000000000000000000000
(.stop 95 t17351 t20666)
(.right true 193437500000000000000000000
(.stop 95 t17351 t20670)
(.stop 159 t17351 t20671))))))
(.left false 562500000000000000000000000
(.right false 428750000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t17357 t20743)
(.stop 63 t17358 t20743))
(.left true 714277343750000000000000000
(.stop 95 t17357 t20665)
(.stop 63 t17358 t20665)))
(.right false 428750000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t17353 t20743)
(.stop 95 t17354 t20743))
(.left true 714277343750000000000000000
(.stop 95 t17353 t20665)
(.stop 95 t17354 t20665)))))
(.left true 614609375000000000000000000
(.left false 562500000000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17355 t20677)
(.right true 193437500000000000000000000
(.stop 127 t17355 t20679)
(.left true 482905273437500000000000000
(.left false 531250000000000000000000000
(.stop 255 t18045 t20680)
(.stop 191 t18046 t20680))
(.left false 531250000000000000000000000
(.stop 159 t18047 t20680)
(.stop 159 t18048 t20680)))))
(.right true 163750000000000000000000000
(.stop 127 t17355 t20681)
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 127 t18041 t20755)
(.left false 531250000000000000000000000
(.right false 643125000000000000000000000
(.stop 159 t18045 t20757)
(.stop 191 t18045 t20758))
(.stop 255 t18046 t20756)))
(.left false 531250000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18047 t20755)
(.stop 255 t18047 t20756))
(.right true 193437500000000000000000000
(.stop 95 t18048 t20755)
(.stop 191 t18048 t20756))))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17356 t20677)
(.left true 568334960937500000000000000
(.stop 255 t17399 t20678)
(.stop 95 t17400 t20678)))
(.right true 163750000000000000000000000
(.stop 95 t17356 t20681)
(.left true 568334960937500000000000000
(.left false 531250000000000000000000000
(.stop 191 t18049 t20682)
(.stop 191 t18050 t20682))
(.stop 127 t17400 t20682)))))
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17350 t20677)
(.right true 193437500000000000000000000
(.stop 127 t17350 t20679)
(.left true 482905273437500000000000000
(.right false 557375000000000000000000000
(.stop 159 t18043 t20759)
(.stop 191 t18043 t20760))
(.stop 255 t18044 t20680))))
(.right true 163750000000000000000000000
(.stop 127 t17350 t20681)
(.left true 482905273437500000000000000
(.right true 193437500000000000000000000
(.stop 127 t18043 t20755)
(.left false 593750000000000000000000000
(.stop 191 t18053 t20756)
(.stop 159 t18054 t20756)))
(.right true 193437500000000000000000000
(.stop 127 t18044 t20755)
(.left false 593750000000000000000000000
(.stop 159 t18051 t20756)
(.stop 159 t18052 t20756))))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17351 t20677)
(.left true 568334960937500000000000000
(.right true 193437500000000000000000000
(.stop 95 t17393 t20679)
(.stop 159 t17393 t20680))
(.stop 127 t17394 t20678)))
(.right true 163750000000000000000000000
(.stop 127 t17351 t20681)
(.left true 568334960937500000000000000
(.right true 193437500000000000000000000
(.stop 127 t17393 t20755)
(.stop 255 t17393 t20756))
(.stop 159 t17394 t20682))))))
(.left false 562500000000000000000000000
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.stop 95 t17357 t20675)
(.stop 127 t17357 t20676))
(.stop 127 t17358 t20771))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.stop 127 t17353 t20675)
(.stop 159 t17353 t20676))
(.right false 600250000000000000000000000
(.stop 95 t17354 t20675)
(.stop 95 t17354 t20676))))))
(.right false 514500000000000000000000000
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.left false 687500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17359 t20663)
(.right true 193437500000000000000000000
(.stop 127 t17359 t20668)
(.right false 385875000000000000000000000
(.stop 159 t17359 t20672)
(.stop 159 t17359 t20673))))
(.right true 163750000000000000000000000
(.stop 95 t17360 t20663)
(.right true 193437500000000000000000000
(.stop 95 t17360 t20668)
(.stop 127 t17360 t20669))))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17361 t20663)
(.right true 193437500000000000000000000
(.stop 127 t17361 t20668)
(.right false 385875000000000000000000000
(.stop 159 t17361 t20672)
(.stop 159 t17361 t20673))))
(.right true 163750000000000000000000000
(.stop 127 t17362 t20663)
(.right true 193437500000000000000000000
(.stop 127 t17362 t20668)
(.stop 127 t17362 t20669)))))
(.left true 524433593750000000000000000
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17359 t20666)
(.right true 193437500000000000000000000
(.stop 127 t17359 t20670)
(.right false 471625000000000000000000000
(.stop 191 t17359 t20689)
(.stop 191 t17359 t20690))))
(.right true 163750000000000000000000000
(.stop 127 t17361 t20666)
(.right true 193437500000000000000000000
(.stop 127 t17361 t20670)
(.stop 319 t17361 t20671))))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17360 t20666)
(.right true 193437500000000000000000000
(.stop 127 t17360 t20670)
(.stop 159 t17360 t20671)))
(.right true 163750000000000000000000000
(.stop 127 t17362 t20666)
(.right true 193437500000000000000000000
(.stop 127 t17362 t20670)
(.stop 159 t17362 t20671))))))
(.right false 428750000000000000000000000
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.stop 127 t17365 t20743)
(.stop 95 t17366 t20743))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17367 t20663)
(.stop 95 t17367 t20664))
(.stop 127 t17370 t20743)))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.stop 159 t17365 t20665)
(.stop 127 t17366 t20665))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17367 t20666)
(.stop 127 t17367 t20667))
(.stop 159 t17370 t20665)))))
(.left true 614609375000000000000000000
(.left true 524433593750000000000000000
(.right false 600250000000000000000000000
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17359 t20677)
(.right true 193437500000000000000000000
(.stop 159 t17359 t20679)
(.left true 482905273437500000000000000
(.stop 191 t18057 t20680)
(.stop 159 t18058 t20680))))
(.right true 163750000000000000000000000
(.stop 127 t17361 t20677)
(.right true 193437500000000000000000000
(.stop 127 t17361 t20679)
(.stop 191 t17361 t20680))))
(.left false 687500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17359 t20681)
(.right true 193437500000000000000000000
(.stop 159 t17359 t20755)
(.left true 482905273437500000000000000
(.stop 191 t18057 t20756)
(.stop 191 t18058 t20756))))
(.right true 163750000000000000000000000
(.stop 127 t17361 t20681)
(.right true 193437500000000000000000000
(.stop 159 t17361 t20755)
(.stop 255 t17361 t20756)))))
(.left false 687500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17360 t20677)
(.left true 568334960937500000000000000
(.stop 255 t17377 t20678)
(.stop 127 t17378 t20678)))
(.right true 163750000000000000000000000
(.stop 159 t17360 t20681)
(.left true 568334960937500000000000000
(.stop 255 t17377 t20682)
(.stop 159 t17378 t20682))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t17362 t20677)
(.right true 193437500000000000000000000
(.stop 127 t17362 t20679)
(.stop 159 t17362 t20680)))
(.right true 163750000000000000000000000
(.stop 159 t17362 t20681)
(.left true 568334960937500000000000000
(.stop 191 t17380 t20682)
(.stop 159 t17382 t20682))))))
(.left false 687500000000000000000000000
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.stop 159 t17365 t20675)
(.stop 255 t17365 t20676))
(.right false 600250000000000000000000000
(.stop 127 t17366 t20675)
(.stop 159 t17366 t20676)))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17367 t20677)
(.stop 127 t17367 t20678))
(.right true 163750000000000000000000000
(.stop 159 t17367 t20681)
(.stop 159 t17367 t20682)))
(.right false 600250000000000000000000000
(.stop 191 t17370 t20675)
(.stop 191 t17370 t20676)))))))
(.left false 625000000000000000000000000
(.right false 514500000000000000000000000
(.left true 1070234375000000000000000000
(.left false 562500000000000000000000000
(.stop 63 t17443 t20768)
(.left true 942089843750000000000000000
(.stop 63 t17445 t20768)
(.stop 47 t17446 t20768)))
(.stop 47 t17447 t20768))
(.left true 1070234375000000000000000000
(.left false 562500000000000000000000000
(.stop 127 t17443 t20771)
(.left true 942089843750000000000000000
(.stop 95 t17445 t20771)
(.stop 47 t17446 t20771)))
(.stop 47 t17447 t20771)))
(.right false 514500000000000000000000000
(.left true 1070234375000000000000000000
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.right false 428750000000000000000000000
(.stop 63 t17450 t20743)
(.stop 63 t17450 t20665))
(.stop 63 t17451 t20768))
(.left true 942089843750000000000000000
(.right false 428750000000000000000000000
(.stop 95 t17452 t20743)
(.stop 95 t17452 t20665))
(.stop 63 t17453 t20768)))
(.stop 95 t18040 t20768))
(.left true 1070234375000000000000000000
(.left false 687500000000000000000000000
(.left true 942089843750000000000000000
(.stop 127 t17450 t20771)
(.stop 63 t17451 t20771))
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.stop 95 t17452 t20675)
(.stop 95 t17452 t20676))
(.stop 63 t17453 t20771)))
(.stop 95 t18040 t20771)))))))
(.left true 443750000000000000000000000
(.right false 343000000000000000000000000
(.right false 171500000000000000000000000
(.left false 875000000000000000000000000
(.right false 85750000000000000000000000
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17458 t20684)
(.right false 42875000000000000000000000
(.stop 95 t17458 t20832)
(.stop 95 t17458 t20833)))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17459 t20684)
(.right false 42875000000000000000000000
(.left false 812500000000000000000000000
(.stop 95 t18061 t20832)
(.stop 95 t18062 t20832))
(.left false 812500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18061 t20865)
(.stop 95 t18061 t20866))
(.right true 193437500000000000000000000
(.stop 95 t18062 t20865)
(.stop 95 t18062 t20866)))))
(.right true 163750000000000000000000000
(.stop 95 t17460 t20684)
(.left false 812500000000000000000000000
(.right false 42875000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18065 t20832)
(.stop 95 t18066 t20832))
(.left true 372558593750000000000000000
(.stop 127 t18065 t20833)
(.stop 127 t18066 t20833)))
(.right false 42875000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18067 t20832)
(.stop 95 t18068 t20832))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18067 t20865)
(.stop 95 t18067 t20866))
(.right true 193437500000000000000000000
(.stop 95 t18068 t20865)
(.stop 95 t18068 t20866))))))))
(.left true 215937500000000000000000000
(.right false 128625000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17458 t20867)
(.right true 193437500000000000000000000
(.stop 95 t17458 t20834)
(.stop 95 t17458 t20835)))
(.right true 163750000000000000000000000
(.stop 95 t17458 t20688)
(.right true 193437500000000000000000000
(.stop 95 t17458 t20836)
(.stop 127 t17458 t20837))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17459 t20642)
(.right false 128625000000000000000000000
(.left false 812500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18061 t20834)
(.stop 127 t18061 t20835))
(.right true 193437500000000000000000000
(.stop 95 t18062 t20834)
(.stop 127 t18062 t20835)))
(.right true 193437500000000000000000000
(.stop 95 t17459 t20836)
(.left false 812500000000000000000000000
(.left true 258652343750000000000000000
(.stop 95 t18069 t20837)
(.stop 127 t18070 t20837))
(.left true 258652343750000000000000000
(.stop 95 t18071 t20837)
(.stop 127 t18072 t20837))))))
(.right true 163750000000000000000000000
(.stop 127 t17460 t20642)
(.right false 128625000000000000000000000
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18065 t20834)
(.stop 127 t18065 t20835))
(.right true 193437500000000000000000000
(.stop 95 t18066 t20834)
(.stop 127 t18066 t20835)))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18067 t20834)
(.stop 127 t18067 t20835))
(.right true 193437500000000000000000000
(.stop 95 t18068 t20834)
(.stop 127 t18068 t20835))))
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18065 t20836)
(.right false 150062500000000000000000000
(.stop 127 t18065 t20868)
(.stop 127 t18065 t20869)))
(.right true 193437500000000000000000000
(.stop 95 t18066 t20836)
(.left false 781250000000000000000000000
(.stop 127 t18073 t20837)
(.stop 127 t18074 t20837))))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18067 t20836)
(.right false 150062500000000000000000000
(.stop 127 t18067 t20868)
(.stop 127 t18067 t20869)))
(.right true 193437500000000000000000000
(.stop 95 t18068 t20836)
(.left false 843750000000000000000000000
(.stop 127 t18077 t20837)
(.stop 127 t18078 t20837))))))))))
(.right false 85750000000000000000000000
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17463 t20684)
(.right false 42875000000000000000000000
(.stop 95 t17463 t20832)
(.stop 95 t17463 t20833)))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17464 t20684)
(.right false 42875000000000000000000000
(.left false 937500000000000000000000000
(.stop 95 t18079 t20832)
(.stop 95 t18080 t20832))
(.left false 937500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18079 t20865)
(.stop 95 t18079 t20866))
(.right true 193437500000000000000000000
(.stop 95 t18080 t20865)
(.stop 95 t18080 t20866)))))
(.right true 163750000000000000000000000
(.stop 95 t17465 t20684)
(.left false 937500000000000000000000000
(.right false 42875000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18081 t20832)
(.stop 127 t18082 t20832))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18081 t20865)
(.stop 95 t18081 t20866))
(.right true 193437500000000000000000000
(.stop 95 t18082 t20865)
(.stop 95 t18082 t20866))))
(.right false 42875000000000000000000000
(.left true 372558593750000000000000000
(.stop 95 t18085 t20832)
(.stop 127 t18086 t20832))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18085 t20865)
(.stop 95 t18085 t20866))
(.right true 193437500000000000000000000
(.stop 95 t18086 t20865)
(.stop 95 t18086 t20866))))))))
(.left true 215937500000000000000000000
(.right false 128625000000000000000000000
(.right true 163750000000000000000000000
(.stop 63 t17463 t20867)
(.right true 193437500000000000000000000
(.stop 95 t17463 t20834)
(.stop 95 t17463 t20835)))
(.right true 163750000000000000000000000
(.stop 95 t17463 t20688)
(.right true 193437500000000000000000000
(.stop 95 t17463 t20836)
(.stop 127 t17463 t20837))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17464 t20642)
(.right false 128625000000000000000000000
(.left false 937500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18079 t20834)
(.stop 127 t18079 t20835))
(.right true 193437500000000000000000000
(.stop 95 t18080 t20834)
(.stop 127 t18080 t20835)))
(.left false 937500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18079 t20836)
(.left true 258652343750000000000000000
(.stop 95 t18095 t20837)
(.stop 127 t18096 t20837)))
(.right true 193437500000000000000000000
(.stop 95 t18080 t20836)
(.left true 258652343750000000000000000
(.stop 95 t20870 t20837)
(.stop 127 t20871 t20837))))))
(.right true 163750000000000000000000000
(.stop 159 t17465 t20642)
(.right false 128625000000000000000000000
(.left false 937500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18081 t20834)
(.stop 127 t18081 t20835))
(.right true 193437500000000000000000000
(.stop 95 t18082 t20834)
(.stop 127 t18082 t20835)))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18085 t20834)
(.stop 127 t18085 t20835))
(.right true 193437500000000000000000000
(.stop 95 t18086 t20834)
(.stop 127 t18086 t20835))))
(.left false 937500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17466 t20836)
(.left true 372558593750000000000000000
(.right false 150062500000000000000000000
(.stop 127 t18081 t20868)
(.stop 127 t18081 t20869))
(.left false 906250000000000000000000000
(.stop 127 t18087 t20837)
(.stop 127 t18088 t20837))))
(.right true 193437500000000000000000000
(.stop 95 t17467 t20836)
(.left true 372558593750000000000000000
(.right false 150062500000000000000000000
(.stop 127 t18085 t20868)
(.stop 127 t18085 t20869))
(.left false 968750000000000000000000000
(.stop 127 t18089 t20837)
(.stop 127 t18090 t20837)))))))))))
(.right false 257250000000000000000000000
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17458 t20654)
(.right true 193437500000000000000000000
(.stop 95 t17458 t20772)
(.left false 812500000000000000000000000
(.stop 127 t20872 t20773)
(.stop 127 t20873 t20773))))
(.right true 163750000000000000000000000
(.stop 95 t17458 t20655)
(.right true 193437500000000000000000000
(.stop 95 t17458 t20657)
(.left false 812500000000000000000000000
(.stop 159 t20872 t20658)
(.stop 159 t20873 t20658)))))
(.left true 310859375000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17459 t20654)
(.right true 193437500000000000000000000
(.stop 95 t17459 t20772)
(.left false 812500000000000000000000000
(.left true 258652343750000000000000000
(.stop 127 t18069 t20773)
(.right false 192937500000000000000000000
(.stop 127 t18070 t20874)
(.stop 127 t18070 t20875)))
(.left true 258652343750000000000000000
(.stop 127 t18071 t20773)
(.right false 192937500000000000000000000
(.stop 127 t18072 t20874)
(.stop 127 t18072 t20875))))))
(.right true 163750000000000000000000000
(.stop 95 t17459 t20655)
(.right true 193437500000000000000000000
(.stop 95 t17459 t20657)
(.left false 812500000000000000000000000
(.left true 258652343750000000000000000
(.stop 159 t18069 t20658)
(.right true 212734375000000000000000000
(.stop 95 t18070 t20838)
(.stop 159 t18070 t20839)))
(.left true 258652343750000000000000000
(.stop 159 t18071 t20658)
(.right true 212734375000000000000000000
(.stop 95 t18072 t20838)
(.stop 159 t18072 t20839)))))))
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17460 t20654)
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18065 t20772)
(.right true 212734375000000000000000000
(.stop 95 t18065 t20851)
(.stop 159 t18065 t20852)))
(.right true 193437500000000000000000000
(.stop 95 t18066 t20772)
(.left false 781250000000000000000000000
(.stop 159 t18073 t20773)
(.stop 191 t18074 t20773))))
(.right true 193437500000000000000000000
(.stop 95 t17462 t20772)
(.left true 372558593750000000000000000
(.right false 192937500000000000000000000
(.stop 159 t18067 t20874)
(.stop 191 t18067 t20875))
(.left false 843750000000000000000000000
(.stop 255 t18077 t20773)
(.stop 191 t18078 t20773))))))
(.right true 163750000000000000000000000
(.stop 127 t17460 t20655)
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18065 t20657)
(.right true 212734375000000000000000000
(.stop 95 t18065 t20838)
(.stop 191 t18065 t20839)))
(.right true 193437500000000000000000000
(.stop 95 t18066 t20657)
(.left false 781250000000000000000000000
(.left true 406967773437500000000000000
(.stop 159 t20876 t20658)
(.stop 127 t20877 t20658))
(.left true 406967773437500000000000000
(.stop 159 t20878 t20658)
(.stop 127 t20879 t20658)))))
(.right true 193437500000000000000000000
(.stop 127 t17462 t20657)
(.left true 372558593750000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18067 t20838)
(.stop 255 t18067 t20839))
(.left false 843750000000000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18077 t20838)
(.stop 127 t18077 t20839))
(.right true 212734375000000000000000000
(.stop 95 t18078 t20838)
(.stop 127 t18078 t20839))))))))))
(.left true 215937500000000000000000000
(.right false 214375000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17463 t20654)
(.right true 193437500000000000000000000
(.stop 95 t17463 t20772)
(.stop 255 t17463 t20773)))
(.right true 163750000000000000000000000
(.stop 95 t17463 t20655)
(.right true 193437500000000000000000000
(.stop 95 t17463 t20657)
(.left false 937500000000000000000000000
(.stop 127 t20880 t20658)
(.stop 127 t20881 t20658)))))
(.right false 214375000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17464 t20654)
(.right true 193437500000000000000000000
(.stop 95 t17464 t20772)
(.left false 937500000000000000000000000
(.left true 258652343750000000000000000
(.stop 127 t18095 t20773)
(.stop 159 t18096 t20773))
(.left true 258652343750000000000000000
(.stop 127 t20870 t20773)
(.stop 159 t20871 t20773)))))
(.right true 163750000000000000000000000
(.stop 127 t17465 t20654)
(.left false 937500000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17466 t20772)
(.left true 372558593750000000000000000
(.right false 192937500000000000000000000
(.stop 159 t18081 t20874)
(.stop 159 t18081 t20875))
(.left false 906250000000000000000000000
(.stop 191 t18087 t20773)
(.stop 159 t18088 t20773))))
(.right true 193437500000000000000000000
(.stop 95 t17467 t20772)
(.left true 372558593750000000000000000
(.right false 192937500000000000000000000
(.stop 127 t18085 t20874)
(.stop 159 t18085 t20875))
(.left false 968750000000000000000000000
(.stop 159 t18089 t20773)
(.stop 127 t18090 t20773)))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17464 t20655)
(.right true 193437500000000000000000000
(.stop 95 t17464 t20657)
(.left false 937500000000000000000000000
(.left true 258652343750000000000000000
(.stop 159 t18095 t20658)
(.stop 255 t18096 t20658))
(.left true 258652343750000000000000000
(.stop 127 t20870 t20658)
(.stop 159 t20871 t20658)))))
(.right true 163750000000000000000000000
(.stop 127 t17465 t20655)
(.left false 937500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17466 t20657)
(.left true 372558593750000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18081 t20838)
(.stop 159 t18081 t20839))
(.left false 906250000000000000000000000
(.stop 255 t18087 t20658)
(.stop 191 t18088 t20658))))
(.right true 193437500000000000000000000
(.stop 127 t17467 t20657)
(.left true 372558593750000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18085 t20838)
(.stop 159 t18085 t20839))
(.left false 968750000000000000000000000
(.stop 159 t18089 t20658)
(.stop 159 t18090 t20658))))))))))
(.left false 875000000000000000000000000
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17458 t20648)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17458 t20659)
(.left false 812500000000000000000000000
(.stop 255 t20872 t20660)
(.stop 191 t20873 t20660)))
(.right true 193437500000000000000000000
(.stop 95 t17458 t20661)
(.left false 812500000000000000000000000
(.stop 255 t20872 t20662)
(.stop 191 t20873 t20662)))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17459 t20648)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17459 t20659)
(.left false 812500000000000000000000000
(.left true 258652343750000000000000000
(.stop 191 t18069 t20660)
(.right true 212734375000000000000000000
(.stop 95 t18070 t20843)
(.stop 191 t18070 t20844)))
(.left true 258652343750000000000000000
(.stop 191 t18071 t20660)
(.right true 212734375000000000000000000
(.stop 95 t18072 t20843)
(.stop 159 t18072 t20844)))))
(.right true 193437500000000000000000000
(.stop 127 t17459 t20661)
(.left false 812500000000000000000000000
(.left true 258652343750000000000000000
(.stop 191 t18069 t20662)
(.right true 212734375000000000000000000
(.stop 95 t18070 t20845)
(.stop 159 t18070 t20846)))
(.left true 258652343750000000000000000
(.stop 191 t18071 t20662)
(.stop 255 t18072 t20662))))))
(.right true 163750000000000000000000000
(.left false 812500000000000000000000000
(.stop 127 t17461 t20648)
(.stop 127 t17462 t20648))
(.right false 300125000000000000000000000
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18065 t20659)
(.right true 212734375000000000000000000
(.stop 95 t18065 t20843)
(.stop 255 t18065 t20844)))
(.right true 193437500000000000000000000
(.stop 95 t18066 t20659)
(.left true 406967773437500000000000000
(.right true 212734375000000000000000000
(.stop 95 t18093 t20843)
(.stop 159 t18093 t20844))
(.stop 191 t18094 t20660))))
(.right true 193437500000000000000000000
(.stop 127 t17462 t20659)
(.left true 372558593750000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18067 t20843)
(.stop 191 t18067 t20844))
(.right true 212734375000000000000000000
(.stop 95 t18068 t20843)
(.stop 191 t18068 t20844)))))
(.left false 812500000000000000000000000
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t18065 t20661)
(.right true 212734375000000000000000000
(.stop 127 t18065 t20845)
(.stop 191 t18065 t20846)))
(.right true 193437500000000000000000000
(.stop 95 t18066 t20661)
(.left true 406967773437500000000000000
(.stop 191 t18093 t20662)
(.stop 159 t18094 t20662))))
(.right true 193437500000000000000000000
(.stop 127 t17462 t20661)
(.left true 372558593750000000000000000
(.stop 255 t18067 t20662)
(.stop 255 t18068 t20662))))))))
(.left true 215937500000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17463 t20648)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17463 t20659)
(.left false 937500000000000000000000000
(.stop 159 t20880 t20660)
(.stop 159 t20881 t20660)))
(.right true 193437500000000000000000000
(.stop 95 t17463 t20661)
(.left false 937500000000000000000000000
(.stop 191 t20880 t20662)
(.stop 159 t20881 t20662)))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17464 t20648)
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17464 t20659)
(.left false 937500000000000000000000000
(.left true 258652343750000000000000000
(.stop 159 t18095 t20660)
(.stop 255 t18096 t20660))
(.left true 258652343750000000000000000
(.stop 159 t20870 t20660)
(.stop 159 t20871 t20660))))
(.right true 193437500000000000000000000
(.stop 127 t17464 t20661)
(.left false 937500000000000000000000000
(.left true 258652343750000000000000000
(.stop 159 t18095 t20662)
(.stop 191 t18096 t20662))
(.stop 255 t18080 t20662)))))
(.right true 163750000000000000000000000
(.stop 191 t17465 t20648)
(.right false 300125000000000000000000000
(.left false 937500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17466 t20659)
(.left true 372558593750000000000000000
(.right true 212734375000000000000000000
(.stop 95 t18081 t20843)
(.stop 159 t18081 t20844))
(.right true 212734375000000000000000000
(.stop 95 t18082 t20843)
(.stop 159 t18082 t20844))))
(.right true 193437500000000000000000000
(.stop 127 t17467 t20659)
(.left true 372558593750000000000000000
(.stop 191 t18085 t20660)
(.stop 191 t18086 t20660))))
(.left false 937500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17466 t20661)
(.left true 372558593750000000000000000
(.stop 191 t18081 t20662)
(.stop 191 t18082 t20662)))
(.right true 193437500000000000000000000
(.stop 127 t17467 t20661)
(.left true 372558593750000000000000000
(.stop 159 t18085 t20662)
(.stop 159 t18086 t20662)))))))))))
(.right false 514500000000000000000000000
(.right false 428750000000000000000000000
(.left true 215937500000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17458 t20663)
(.right true 193437500000000000000000000
(.stop 127 t17458 t20668)
(.right false 385875000000000000000000000
(.left false 812500000000000000000000000
(.stop 255 t20872 t20672)
(.stop 191 t20873 t20672))
(.left false 812500000000000000000000000
(.stop 191 t20872 t20673)
(.stop 191 t20873 t20673)))))
(.right true 163750000000000000000000000
(.stop 95 t17463 t20663)
(.right true 193437500000000000000000000
(.stop 127 t17463 t20668)
(.right false 385875000000000000000000000
(.stop 359 t17463 t20672)
(.stop 255 t17463 t20673)))))
(.left false 875000000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17459 t20663)
(.right true 193437500000000000000000000
(.stop 127 t17459 t20668)
(.right false 385875000000000000000000000
(.left false 812500000000000000000000000
(.left true 258652343750000000000000000
(.stop 191 t18069 t20672)
(.stop 191 t18070 t20672))
(.left true 258652343750000000000000000
(.stop 159 t18071 t20672)
(.stop 191 t18072 t20672)))
(.left false 812500000000000000000000000
(.left true 258652343750000000000000000
(.stop 159 t18069 t20673)
(.stop 159 t18070 t20673))
(.stop 255 t18062 t20673)))))
(.right true 163750000000000000000000000
(.stop 255 t17460 t20663)
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17469 t20668)
(.left false 812500000000000000000000000
(.right false 385875000000000000000000000
(.stop 255 t18065 t20672)
(.stop 159 t18065 t20673))
(.right false 385875000000000000000000000
(.stop 191 t18067 t20672)
(.stop 159 t18067 t20673))))
(.left false 812500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18066 t20668)
(.right false 385875000000000000000000000
(.stop 191 t18066 t20672)
(.stop 159 t18066 t20673)))
(.right true 193437500000000000000000000
(.stop 127 t18068 t20668)
(.right false 385875000000000000000000000
(.stop 159 t18068 t20672)
(.stop 159 t18068 t20673)))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17464 t20663)
(.right true 193437500000000000000000000
(.stop 127 t17464 t20668)
(.right false 385875000000000000000000000
(.left false 937500000000000000000000000
(.stop 255 t18079 t20672)
(.stop 191 t18080 t20672))
(.left false 937500000000000000000000000
(.stop 191 t18079 t20673)
(.stop 159 t18080 t20673)))))
(.right true 163750000000000000000000000
(.stop 159 t17465 t20663)
(.right true 193437500000000000000000000
(.left false 937500000000000000000000000
(.stop 159 t17466 t20668)
(.stop 127 t17467 t20668))
(.left false 937500000000000000000000000
(.right false 385875000000000000000000000
(.left true 372558593750000000000000000
(.stop 159 t18081 t20672)
(.stop 159 t18082 t20672))
(.stop 255 t17466 t20673))
(.right false 385875000000000000000000000
(.stop 255 t17467 t20672)
(.stop 191 t17467 t20673))))))))
(.left true 215937500000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17458 t20666)
(.right true 193437500000000000000000000
(.stop 127 t17458 t20670)
(.right false 471625000000000000000000000
(.stop 255 t17458 t20689)
(.stop 191 t17458 t20690))))
(.right true 163750000000000000000000000
(.stop 95 t17463 t20666)
(.right true 193437500000000000000000000
(.stop 127 t17463 t20670)
(.right false 471625000000000000000000000
(.stop 191 t17463 t20689)
(.stop 159 t17463 t20690)))))
(.left false 875000000000000000000000000
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17459 t20666)
(.right true 193437500000000000000000000
(.stop 127 t17459 t20670)
(.left false 812500000000000000000000000
(.right false 471625000000000000000000000
(.stop 191 t18061 t20689)
(.stop 159 t18061 t20690))
(.right false 471625000000000000000000000
(.stop 159 t18062 t20689)
(.stop 159 t18062 t20690)))))
(.right true 163750000000000000000000000
(.stop 255 t17460 t20666)
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17469 t20670)
(.left false 812500000000000000000000000
(.stop 255 t18065 t20671)
(.stop 191 t18067 t20671)))
(.left false 812500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18066 t20670)
(.stop 255 t18066 t20671))
(.right true 193437500000000000000000000
(.stop 127 t18068 t20670)
(.stop 191 t18068 t20671))))))
(.left true 310859375000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17464 t20666)
(.right true 193437500000000000000000000
(.stop 127 t17464 t20670)
(.right false 471625000000000000000000000
(.stop 255 t17464 t20689)
(.stop 191 t17464 t20690))))
(.right true 163750000000000000000000000
(.stop 159 t17465 t20666)
(.right true 193437500000000000000000000
(.stop 191 t17465 t20670)
(.left true 372558593750000000000000000
(.left false 937500000000000000000000000
(.stop 159 t18081 t20671)
(.stop 159 t18085 t20671))
(.left false 937500000000000000000000000
(.stop 159 t18082 t20671)
(.stop 159 t18086 t20671)))))))))
(.left true 215937500000000000000000000
(.right false 600250000000000000000000000
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17458 t20677)
(.right true 193437500000000000000000000
(.stop 127 t17458 t20679)
(.stop 255 t17458 t20680)))
(.right true 163750000000000000000000000
(.stop 95 t17463 t20677)
(.right true 193437500000000000000000000
(.stop 127 t17463 t20679)
(.stop 191 t17463 t20680))))
(.left false 875000000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17458 t20681)
(.right true 193437500000000000000000000
(.stop 127 t17458 t20755)
(.stop 159 t17458 t20756)))
(.right true 163750000000000000000000000
(.stop 95 t17463 t20681)
(.stop 191 t17463 t20682))))
(.left false 875000000000000000000000000
(.left true 310859375000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17459 t20677)
(.right true 193437500000000000000000000
(.stop 127 t17459 t20679)
(.left true 258652343750000000000000000
(.stop 159 t18097 t20680)
(.stop 191 t18098 t20680))))
(.right true 163750000000000000000000000
(.stop 127 t17459 t20681)
(.right true 193437500000000000000000000
(.stop 127 t17459 t20755)
(.stop 191 t17459 t20756))))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.left true 372558593750000000000000000
(.stop 127 t17469 t20677)
(.stop 127 t17470 t20677))
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17469 t20679)
(.stop 255 t17469 t20680))
(.left false 812500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t18066 t20679)
(.stop 159 t18066 t20680))
(.stop 191 t18068 t20678))))
(.left true 372558593750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17469 t20681)
(.stop 319 t17469 t20682))
(.right true 163750000000000000000000000
(.stop 127 t17470 t20681)
(.left false 812500000000000000000000000
(.stop 191 t18066 t20682)
(.stop 159 t18068 t20682))))))
(.left true 310859375000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17464 t20677)
(.right true 193437500000000000000000000
(.stop 127 t17464 t20679)
(.stop 191 t17464 t20680)))
(.right true 163750000000000000000000000
(.stop 95 t17464 t20681)
(.stop 191 t17464 t20682)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t17465 t20677)
(.left true 372558593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17471 t20679)
(.stop 159 t17471 t20680))
(.left false 937500000000000000000000000
(.stop 159 t18082 t20678)
(.stop 159 t18086 t20678))))
(.right true 163750000000000000000000000
(.stop 159 t17465 t20681)
(.left true 372558593750000000000000000
(.stop 159 t17471 t20682)
(.stop 191 t17472 t20682)))))))))
(.right false 343000000000000000000000000
(.left true 823437500000000000000000000
(.left false 875000000000000000000000000
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17473 t20684)
(.right false 42875000000000000000000000
(.stop 95 t17473 t20832)
(.stop 95 t17473 t20833)))
(.right true 163750000000000000000000000
(.stop 95 t17480 t20684)
(.stop 95 t17480 t20685)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17476 t20684)
(.right false 42875000000000000000000000
(.stop 95 t17476 t20832)
(.right true 193437500000000000000000000
(.stop 95 t17476 t20865)
(.stop 95 t17476 t20866))))
(.right true 163750000000000000000000000
(.stop 95 t17477 t20684)
(.stop 127 t17477 t20685))))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t20723 t20642)
(.left true 524433593750000000000000000
(.right false 128625000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17473 t20834)
(.stop 95 t17473 t20835))
(.right true 193437500000000000000000000
(.stop 95 t17473 t20836)
(.stop 127 t17473 t20837)))
(.right false 128625000000000000000000000
(.stop 95 t17480 t20652)
(.stop 95 t17480 t20653))))
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17476 t20642)
(.stop 95 t17477 t20642))
(.left true 524433593750000000000000000
(.right false 128625000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17476 t20834)
(.stop 127 t17476 t20835))
(.right true 193437500000000000000000000
(.stop 95 t17476 t20836)
(.left false 843750000000000000000000000
(.stop 127 t18103 t20837)
(.stop 127 t18104 t20837))))
(.right false 128625000000000000000000000
(.stop 95 t17477 t20652)
(.stop 127 t17477 t20653))))))
(.right false 85750000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.stop 95 t18105 t20640)
(.stop 95 t18106 t20640))
(.left true 714277343750000000000000000
(.stop 127 t18107 t20640)
(.stop 95 t18111 t20640)))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.stop 159 t18105 t20641)
(.stop 95 t18106 t20641))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18107 t20642)
(.stop 95 t18107 t20643))
(.right true 163750000000000000000000000
(.stop 95 t18111 t20642)
(.stop 95 t18111 t20643))))))
(.right false 257250000000000000000000000
(.left true 614609375000000000000000000
(.right false 214375000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17473 t20654)
(.right true 193437500000000000000000000
(.stop 95 t17473 t20772)
(.stop 159 t17473 t20773)))
(.right true 163750000000000000000000000
(.stop 95 t17480 t20654)
(.stop 127 t17480 t20646)))
(.right true 163750000000000000000000000
(.stop 127 t20724 t20654)
(.left true 524433593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17476 t20772)
(.left false 843750000000000000000000000
(.stop 127 t18103 t20773)
(.stop 127 t18104 t20773)))
(.stop 159 t17477 t20646))))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17473 t20655)
(.right true 193437500000000000000000000
(.stop 95 t17473 t20657)
(.left true 482905273437500000000000000
(.stop 127 t18112 t20658)
(.stop 127 t18113 t20658))))
(.right true 163750000000000000000000000
(.stop 95 t17480 t20655)
(.stop 127 t17480 t20647)))
(.right true 163750000000000000000000000
(.stop 127 t20724 t20655)
(.left true 524433593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17476 t20657)
(.left false 843750000000000000000000000
(.stop 127 t18103 t20658)
(.stop 159 t18104 t20658)))
(.stop 255 t17477 t20647)))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right false 214375000000000000000000000
(.stop 95 t18105 t20656)
(.stop 95 t18105 t20882))
(.right true 163750000000000000000000000
(.stop 95 t18106 t20645)
(.stop 95 t18106 t20739)))
(.left true 714277343750000000000000000
(.right false 214375000000000000000000000
(.stop 127 t18107 t20656)
(.stop 127 t18107 t20882))
(.right true 163750000000000000000000000
(.stop 95 t18111 t20645)
(.stop 95 t18111 t20739)))))
(.left true 614609375000000000000000000
(.right true 163750000000000000000000000
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t17473 t20648)
(.stop 127 t17480 t20648))
(.left true 524433593750000000000000000
(.stop 127 t17476 t20648)
(.stop 127 t17477 t20648)))
(.left false 812500000000000000000000000
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17473 t20659)
(.stop 191 t17473 t20660))
(.right true 193437500000000000000000000
(.stop 95 t17473 t20661)
(.stop 191 t17473 t20662)))
(.right false 300125000000000000000000000
(.stop 159 t17480 t20650)
(.stop 159 t17480 t20651)))
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17476 t20659)
(.stop 319 t17476 t20660))
(.right true 193437500000000000000000000
(.stop 95 t17476 t20661)
(.stop 159 t17476 t20662)))
(.right false 300125000000000000000000000
(.stop 191 t17477 t20650)
(.stop 191 t17477 t20651)))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18105 t20648)
(.stop 95 t18105 t20649))
(.right true 163750000000000000000000000
(.stop 95 t18106 t20648)
(.stop 95 t18106 t20649)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18107 t20648)
(.stop 127 t18107 t20649))
(.right true 163750000000000000000000000
(.stop 95 t18111 t20648)
(.stop 95 t18111 t20649)))))))
(.right false 171500000000000000000000000
(.left true 614609375000000000000000000
(.right false 85750000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17517 t20684)
(.right false 42875000000000000000000000
(.stop 127 t17517 t20832)
(.right true 193437500000000000000000000
(.stop 95 t17517 t20865)
(.stop 95 t17517 t20866))))
(.right true 163750000000000000000000000
(.stop 95 t17518 t20684)
(.right false 42875000000000000000000000
(.stop 95 t17518 t20832)
(.stop 95 t17518 t20833))))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t17521 t20684)
(.right false 42875000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17521 t20883)
(.stop 95 t17521 t20884))
(.right true 193437500000000000000000000
(.stop 95 t17521 t20865)
(.stop 95 t17521 t20866))))
(.right true 163750000000000000000000000
(.stop 95 t17524 t20684)
(.right false 42875000000000000000000000
(.stop 95 t17524 t20832)
(.stop 127 t17524 t20833)))))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17517 t20642)
(.stop 95 t17518 t20642))
(.left true 524433593750000000000000000
(.right false 128625000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17517 t20834)
(.stop 127 t17517 t20835))
(.right true 193437500000000000000000000
(.stop 95 t17517 t20836)
(.left false 906250000000000000000000000
(.stop 127 t18119 t20837)
(.stop 127 t18120 t20837))))
(.right false 128625000000000000000000000
(.stop 127 t17518 t20652)
(.right true 193437500000000000000000000
(.stop 95 t17518 t20836)
(.stop 95 t17518 t20837)))))
(.right true 163750000000000000000000000
(.left true 524433593750000000000000000
(.stop 95 t17521 t20642)
(.stop 95 t17524 t20642))
(.right false 128625000000000000000000000
(.left true 524433593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17521 t20834)
(.left false 968750000000000000000000000
(.stop 95 t18121 t20835)
(.stop 95 t18122 t20835)))
(.right true 193437500000000000000000000
(.stop 95 t17524 t20834)
(.stop 95 t17524 t20835)))
(.left true 524433593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17521 t20836)
(.left false 968750000000000000000000000
(.stop 127 t18121 t20837)
(.stop 127 t18122 t20837)))
(.right true 193437500000000000000000000
(.stop 95 t17524 t20836)
(.stop 95 t17524 t20837)))))))
(.right false 85750000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18134 t20684)
(.stop 95 t18134 t20685))
(.right true 163750000000000000000000000
(.stop 95 t18139 t20684)
(.stop 95 t18139 t20685)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18137 t20684)
(.stop 95 t18137 t20685))
(.right true 163750000000000000000000000
(.stop 95 t18140 t20684)
(.stop 95 t18140 t20685))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18134 t20642)
(.stop 95 t18134 t20643))
(.right true 163750000000000000000000000
(.stop 95 t18139 t20642)
(.stop 95 t18139 t20643)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18137 t20642)
(.stop 127 t18137 t20643))
(.right true 163750000000000000000000000
(.stop 95 t18140 t20642)
(.stop 95 t18140 t20643))))))
(.right false 257250000000000000000000000
(.left true 614609375000000000000000000
(.right false 214375000000000000000000000
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t20725 t20654)
(.left true 524433593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17517 t20772)
(.left false 906250000000000000000000000
(.stop 127 t18119 t20773)
(.stop 127 t18120 t20773)))
(.right true 193437500000000000000000000
(.stop 95 t17518 t20772)
(.stop 95 t17518 t20773))))
(.right true 163750000000000000000000000
(.stop 127 t20726 t20654)
(.left true 524433593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17521 t20772)
(.left false 968750000000000000000000000
(.stop 127 t18121 t20773)
(.stop 127 t18122 t20773)))
(.right true 193437500000000000000000000
(.stop 95 t17524 t20772)
(.stop 127 t17524 t20773)))))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t20725 t20655)
(.left true 524433593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17517 t20657)
(.left false 906250000000000000000000000
(.stop 159 t18119 t20658)
(.stop 159 t18120 t20658)))
(.right true 193437500000000000000000000
(.stop 95 t17518 t20657)
(.stop 127 t17518 t20658))))
(.right true 163750000000000000000000000
(.stop 127 t20726 t20655)
(.left true 524433593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17521 t20657)
(.left false 968750000000000000000000000
(.stop 127 t18121 t20658)
(.stop 127 t18122 t20658)))
(.right true 193437500000000000000000000
(.stop 95 t17524 t20657)
(.stop 127 t17524 t20658))))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right false 214375000000000000000000000
(.stop 127 t18134 t20656)
(.stop 159 t18134 t20882))
(.right false 214375000000000000000000000
(.stop 127 t18139 t20656)
(.stop 127 t18139 t20882)))
(.left true 714277343750000000000000000
(.right false 214375000000000000000000000
(.stop 191 t18137 t20656)
(.stop 255 t18137 t20882))
(.right false 214375000000000000000000000
(.stop 127 t18140 t20656)
(.stop 127 t18140 t20882)))))
(.left true 614609375000000000000000000
(.right true 163750000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t17517 t20648)
(.stop 127 t17518 t20648))
(.left true 524433593750000000000000000
(.stop 127 t17521 t20648)
(.stop 127 t17524 t20648)))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17517 t20659)
(.stop 191 t17517 t20660))
(.right true 193437500000000000000000000
(.stop 95 t17517 t20661)
(.stop 159 t17517 t20662)))
(.right false 300125000000000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17518 t20659)
(.stop 127 t17518 t20660))
(.stop 191 t17518 t20651)))
(.right false 300125000000000000000000000
(.left true 524433593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17521 t20659)
(.stop 159 t17521 t20660))
(.right true 193437500000000000000000000
(.stop 95 t17524 t20659)
(.stop 127 t17524 t20660)))
(.left true 524433593750000000000000000
(.right true 193437500000000000000000000
(.stop 95 t17521 t20661)
(.stop 159 t17521 t20662))
(.stop 159 t17524 t20651)))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18134 t20648)
(.stop 159 t18134 t20649))
(.right true 163750000000000000000000000
(.stop 127 t18139 t20648)
(.stop 95 t18139 t20649)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18137 t20648)
(.right false 300125000000000000000000000
(.stop 95 t18137 t20650)
(.stop 127 t18137 t20651)))
(.right true 163750000000000000000000000
(.stop 127 t18140 t20648)
(.stop 127 t18140 t20649))))))))
(.left false 875000000000000000000000000
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t17650 t20738)
(.stop 63 t17651 t20738))
(.left true 942089843750000000000000000
(.right false 85750000000000000000000000
(.stop 95 t18141 t20640)
(.stop 95 t18141 t20641))
(.stop 63 t17656 t20738)))
(.right false 257250000000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t17650 t20644)
(.stop 63 t17651 t20644))
(.left true 942089843750000000000000000
(.stop 95 t18141 t20644)
(.stop 63 t17656 t20644)))
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t17650 t20740)
(.stop 63 t17651 t20740))
(.left true 942089843750000000000000000
(.stop 95 t18141 t20740)
(.stop 63 t17656 t20740)))))
(.right false 171500000000000000000000000
(.left false 812500000000000000000000000
(.stop 47 t17663 t20738)
(.stop 47 t17664 t20738))
(.left false 812500000000000000000000000
(.stop 47 t17663 t20766)
(.stop 63 t17664 t20766))))
(.left true 1070234375000000000000000000
(.right false 171500000000000000000000000
(.left false 937500000000000000000000000
(.right false 85750000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t18142 t20640)
(.stop 63 t17675 t20640))
(.left true 942089843750000000000000000
(.stop 127 t18142 t20641)
(.stop 63 t17675 t20641)))
(.right false 85750000000000000000000000
(.left true 942089843750000000000000000
(.stop 127 t18145 t20640)
(.stop 63 t17680 t20640))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18145 t20642)
(.stop 95 t18145 t20643))
(.stop 95 t17680 t20641))))
(.right false 257250000000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18142 t20645)
(.stop 95 t18142 t20739))
(.stop 63 t17675 t20644))
(.left true 942089843750000000000000000
(.right false 214375000000000000000000000
(.stop 95 t18145 t20656)
(.stop 95 t18145 t20882))
(.stop 95 t17680 t20644)))
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18142 t20648)
(.stop 95 t18142 t20649))
(.stop 95 t17675 t20740))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.stop 95 t18145 t20648)
(.stop 95 t18145 t20649))
(.stop 95 t17680 t20740)))))
(.right false 171500000000000000000000000
(.left false 937500000000000000000000000
(.stop 63 t17685 t20738)
(.stop 95 t20732 t20738))
(.left false 937500000000000000000000000
(.right false 257250000000000000000000000
(.stop 63 t17685 t20644)
(.stop 63 t17685 t20740))
(.right false 257250000000000000000000000
(.stop 63 t20732 t20644)
(.stop 95 t20732 t20740)))))))
(.left true 823437500000000000000000000
(.right false 514500000000000000000000000
(.left false 875000000000000000000000000
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 255 t20885 t20663)
(.left false 812500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17473 t20668)
(.right false 385875000000000000000000000
(.stop 159 t17473 t20672)
(.stop 159 t17473 t20673)))
(.right true 193437500000000000000000000
(.stop 127 t17476 t20668)
(.right false 385875000000000000000000000
(.stop 159 t17476 t20672)
(.stop 159 t17476 t20673)))))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17480 t20663)
(.right true 193437500000000000000000000
(.stop 127 t17480 t20668)
(.stop 159 t17480 t20669)))
(.right true 163750000000000000000000000
(.stop 127 t17477 t20663)
(.right true 193437500000000000000000000
(.stop 127 t17477 t20668)
(.stop 159 t17477 t20669)))))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 255 t20885 t20666)
(.left false 812500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17473 t20670)
(.stop 191 t17473 t20671))
(.right true 193437500000000000000000000
(.stop 127 t17476 t20670)
(.stop 159 t17476 t20671))))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17480 t20666)
(.right true 193437500000000000000000000
(.stop 127 t17480 t20670)
(.stop 159 t17480 t20671)))
(.right true 163750000000000000000000000
(.stop 127 t17477 t20666)
(.stop 255 t17477 t20667)))))
(.right false 428750000000000000000000000
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18105 t20663)
(.stop 127 t18105 t20664))
(.right true 163750000000000000000000000
(.stop 95 t18106 t20663)
(.stop 95 t18106 t20664)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18107 t20663)
(.stop 127 t18107 t20664))
(.right true 163750000000000000000000000
(.stop 127 t18111 t20663)
(.stop 95 t18111 t20664))))
(.left false 812500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18105 t20666)
(.stop 127 t18105 t20667))
(.right true 163750000000000000000000000
(.stop 127 t18106 t20666)
(.stop 95 t18106 t20667)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18107 t20666)
(.stop 127 t18107 t20667))
(.right true 163750000000000000000000000
(.stop 127 t18111 t20666)
(.stop 127 t18111 t20667))))))
(.left true 614609375000000000000000000
(.right false 428750000000000000000000000
(.right true 163750000000000000000000000
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.stop 127 t17517 t20663)
(.stop 127 t17518 t20663))
(.left true 524433593750000000000000000
(.stop 127 t17521 t20663)
(.stop 127 t17524 t20663)))
(.left false 937500000000000000000000000
(.left true 524433593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17517 t20668)
(.right false 385875000000000000000000000
(.stop 159 t17517 t20672)
(.stop 127 t17517 t20673)))
(.right true 193437500000000000000000000
(.stop 127 t17518 t20668)
(.stop 159 t17518 t20669)))
(.left true 524433593750000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17521 t20668)
(.stop 255 t17521 t20669))
(.right true 193437500000000000000000000
(.stop 127 t17524 t20668)
(.stop 159 t17524 t20669)))))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18148 t20666)
(.left false 937500000000000000000000000
(.stop 255 t17517 t20667)
(.stop 191 t17521 t20667)))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17518 t20666)
(.stop 159 t17518 t20667))
(.right true 163750000000000000000000000
(.stop 127 t17524 t20666)
(.stop 159 t17524 t20667)))))
(.right false 428750000000000000000000000
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18134 t20663)
(.stop 127 t18134 t20664))
(.right true 163750000000000000000000000
(.stop 127 t18139 t20663)
(.stop 127 t18139 t20664)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18137 t20663)
(.stop 127 t18137 t20664))
(.right true 163750000000000000000000000
(.stop 127 t18140 t20663)
(.stop 127 t18140 t20664))))
(.left false 937500000000000000000000000
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18134 t20666)
(.stop 127 t18134 t20667))
(.right true 163750000000000000000000000
(.stop 127 t18139 t20666)
(.stop 127 t18139 t20667)))
(.left true 714277343750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18137 t20666)
(.stop 127 t18137 t20667))
(.right true 163750000000000000000000000
(.stop 127 t18140 t20666)
(.stop 127 t18140 t20667)))))))
(.left false 875000000000000000000000000
(.left true 614609375000000000000000000
(.right false 600250000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 255 t20885 t20677)
(.left false 812500000000000000000000000
(.right true 193437500000000000000000000
(.stop 127 t17473 t20679)
(.stop 159 t17473 t20680))
(.stop 191 t17476 t20678)))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t17480 t20677)
(.stop 191 t17480 t20678))
(.right true 163750000000000000000000000
(.stop 159 t17477 t20677)
(.stop 159 t17477 t20678))))
(.left true 524433593750000000000000000
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17473 t20681)
(.stop 255 t17473 t20682))
(.right true 163750000000000000000000000
(.stop 127 t17476 t20681)
(.stop 159 t17476 t20682)))
(.left false 812500000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t17480 t20681)
(.stop 191 t17480 t20682))
(.right true 163750000000000000000000000
(.stop 159 t17477 t20681)
(.stop 159 t17477 t20682)))))
(.left true 714277343750000000000000000
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18105 t20677)
(.stop 127 t18105 t20678))
(.right true 163750000000000000000000000
(.stop 191 t18105 t20681)
(.stop 159 t18105 t20682)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18107 t20677)
(.stop 159 t18107 t20678))
(.right true 163750000000000000000000000
(.stop 191 t18107 t20681)
(.stop 159 t18107 t20682))))
(.left false 812500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18106 t20677)
(.stop 127 t18106 t20678))
(.right true 163750000000000000000000000
(.stop 159 t18106 t20681)
(.stop 127 t18106 t20682)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18111 t20677)
(.stop 127 t18111 t20678))
(.right true 163750000000000000000000000
(.stop 159 t18111 t20681)
(.stop 127 t18111 t20682))))))
(.left true 614609375000000000000000000
(.right false 600250000000000000000000000
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18148 t20677)
(.left false 937500000000000000000000000
(.stop 159 t17517 t20678)
(.stop 159 t17521 t20678)))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t17518 t20677)
(.stop 159 t17518 t20678))
(.stop 191 t17524 t20675)))
(.left true 524433593750000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18148 t20681)
(.left false 937500000000000000000000000
(.stop 159 t17517 t20682)
(.stop 127 t17521 t20682)))
(.left false 937500000000000000000000000
(.stop 255 t17518 t20676)
(.stop 191 t17524 t20676))))
(.left true 714277343750000000000000000
(.right false 600250000000000000000000000
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.stop 191 t18134 t20677)
(.stop 159 t18134 t20678))
(.right true 163750000000000000000000000
(.stop 159 t18137 t20677)
(.stop 127 t18137 t20678)))
(.left false 937500000000000000000000000
(.right true 163750000000000000000000000
(.stop 191 t18134 t20681)
(.stop 159 t18134 t20682))
(.right true 163750000000000000000000000
(.stop 159 t18137 t20681)
(.stop 159 t18137 t20682))))
(.left false 937500000000000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18139 t20677)
(.stop 127 t18139 t20678))
(.right true 163750000000000000000000000
(.stop 159 t18139 t20681)
(.stop 127 t18139 t20682)))
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 159 t18140 t20677)
(.stop 127 t18140 t20678))
(.right true 163750000000000000000000000
(.stop 159 t18140 t20681)
(.stop 127 t18140 t20682))))))))
(.left false 875000000000000000000000000
(.right false 514500000000000000000000000
(.left true 1070234375000000000000000000
(.left false 812500000000000000000000000
(.right false 428750000000000000000000000
(.left true 942089843750000000000000000
(.stop 95 t17650 t20743)
(.stop 63 t17651 t20743))
(.left true 942089843750000000000000000
(.stop 95 t17650 t20665)
(.stop 63 t17651 t20665)))
(.right false 428750000000000000000000000
(.left true 942089843750000000000000000
(.stop 127 t18141 t20743)
(.stop 63 t17656 t20743))
(.left true 942089843750000000000000000
(.stop 127 t18141 t20665)
(.stop 63 t17656 t20665))))
(.left false 812500000000000000000000000
(.stop 63 t17663 t20768)
(.stop 63 t17664 t20768)))
(.left true 1070234375000000000000000000
(.left false 812500000000000000000000000
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.stop 127 t17650 t20675)
(.stop 127 t17650 t20676))
(.stop 95 t17651 t20771))
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.stop 159 t18141 t20675)
(.stop 159 t18141 t20676))
(.stop 95 t17656 t20771)))
(.left false 812500000000000000000000000
(.stop 63 t17663 t20771)
(.stop 63 t17664 t20771))))
(.right false 514500000000000000000000000
(.left true 1070234375000000000000000000
(.left false 937500000000000000000000000
(.right false 428750000000000000000000000
(.left true 942089843750000000000000000
(.stop 191 t18142 t20743)
(.stop 95 t17675 t20743))
(.left true 942089843750000000000000000
(.stop 191 t18142 t20665)
(.stop 95 t17675 t20665)))
(.right false 428750000000000000000000000
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18145 t20663)
(.stop 95 t18145 t20664))
(.stop 95 t17680 t20743))
(.left true 942089843750000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18145 t20666)
(.stop 95 t18145 t20667))
(.stop 95 t17680 t20665))))
(.left false 937500000000000000000000000
(.left true 1207871093750000000000000000
(.stop 63 t17686 t20768)
(.stop 47 t17687 t20768))
(.left true 1207871093750000000000000000
(.stop 63 t17688 t20768)
(.stop 47 t17689 t20768))))
(.left true 1070234375000000000000000000
(.left false 937500000000000000000000000
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.stop 191 t18142 t20675)
(.stop 191 t18142 t20676))
(.stop 127 t17675 t20771))
(.left true 942089843750000000000000000
(.right false 600250000000000000000000000
(.right true 163750000000000000000000000
(.stop 127 t18145 t20677)
(.stop 95 t18145 t20678))
(.stop 191 t18145 t20676))
(.right false 600250000000000000000000000
(.stop 95 t17680 t20675)
(.stop 95 t17680 t20676))))
(.left false 937500000000000000000000000
(.stop 95 t17685 t20771)
(.left true 1207871093750000000000000000
(.stop 63 t17688 t20771)
(.stop 47 t17689 t20771))))))))))
(.left false 750000000000000000000000000
(.left true 2873750000000000000000000000
(.left true 2038437500000000000000000000
(.left false 625000000000000000000000000
(.right false 343000000000000000000000000
(.stop 47 t17699 t20767)
(.left true 1677734375000000000000000000
(.stop 31 t17700 t20830)
(.stop 23 t17701 t20830)))
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 31 t17702 t20767)
(.stop 23 t17703 t20767))
(.left true 1677734375000000000000000000
(.stop 47 t17702 t20830)
(.stop 23 t17703 t20830))))
(.left false 625000000000000000000000000
(.stop 23 t17704 t20831)
(.stop 31 t17705 t20831)))
(.left true 3860937500000000000000000000
(.left false 625000000000000000000000000
(.stop 15 t17706 t20831)
(.stop 23 t17707 t20831))
(.left false 625000000000000000000000000
(.stop 15 t17708 t20831)
(.stop 15 t17709 t20831))))
(.left true 2873750000000000000000000000
(.left true 2038437500000000000000000000
(.left false 875000000000000000000000000
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.stop 47 t17710 t20767)
(.stop 31 t17711 t20767))
(.left true 1677734375000000000000000000
(.right false 514500000000000000000000000
(.stop 47 t17710 t20768)
(.stop 47 t17710 t20771))
(.stop 31 t17711 t20830)))
(.right false 343000000000000000000000000
(.left true 1677734375000000000000000000
(.left false 937500000000000000000000000
(.stop 47 t17714 t20767)
(.stop 47 t17715 t20767))
(.stop 31 t17716 t20767))
(.left true 1677734375000000000000000000
(.right false 514500000000000000000000000
(.stop 63 t18154 t20768)
(.stop 63 t18154 t20771))
(.stop 31 t17716 t20830))))
(.left false 875000000000000000000000000
(.left true 2437109375000000000000000000
(.stop 23 t17717 t20831)
(.stop 23 t17718 t20831))
(.left true 2437109375000000000000000000
(.stop 31 t17719 t20831)
(.stop 23 t17720 t20831))))
(.left false 875000000000000000000000000
(.left true 3860937500000000000000000000
(.stop 23 t17721 t20831)
(.stop 15 t17722 t20831))
(.left true 3860937500000000000000000000
(.left true 3348359375000000000000000000
(.stop 15 t17723 t20831)
(.stop 15 t17724 t20831))
(.left true 4411484375000000000000000000
(.stop 15 t17725 t20831)
(.stop 11 t17726 t20831))))))))

theorem tree00_ok : Route.test 92 359 61251772749119 tree00 x0 y0 = true := by
  decide +kernel

theorem proved (h : row ∈ pairs) : Packed.Proved (valid_wide row.band) (valid_narrow row.band)
    (pairForm row h) 92 359 row.intermediate := by
  intro i j hi hj
  cases i <;> cases j
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y0_ok tree00_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x0_ok y1_ok tree01_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y0_ok tree10_ok
  · exact Route.sound (gx_ok h) (gy_ok h) x1_ok y1_ok tree11_ok

end Subthree.Marginal.Extreme.Sampling.Cells.Values.Series.Vertex.Cache.Rows.R040
