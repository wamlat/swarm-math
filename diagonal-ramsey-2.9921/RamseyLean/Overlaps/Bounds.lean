module

public import Overlaps.Parameters

/-! The upper profile envelope and the numerical changes of base.
The degree-covering certificate is a separate assertion. -/

@[expose] public section
noncomputable section
namespace Overlaps.Bounds
open Real

/-- Values of 10¹² F(j/400) from profile.txt, for j from 4 through 200. -/
def levels : List ℕ := [
  56001535355, 64851311936, 73715997245, 82518215390, 91130492571, 99522948125,
  107695688668, 115657620678, 123419875652, 130994207461, 138391178439, 145621101276,
  152693015124, 159615599502, 166396691794, 173043771593, 179563595614, 185962400460,
  192245967036, 198419423456, 204487688585, 210455116607, 216325757659, 222103387663,
  227791397264, 233392997606, 238911210769, 244348825856, 249706138591, 254982025835,
  260179528496, 265300329396, 270346122865, 275318422404, 280218833698, 285048919043,
  289809645734, 294502552409, 299129225169, 303691187257, 308190262024, 312628479211,
  317007694721, 321329656765, 325595968026, 329808016257, 333967239434, 338074957936,
  342132325409, 346140539243, 350100673571, 354013718490, 357880680071, 361702452426,
  365479944713, 369213949717, 372905286912, 376554689046, 380162942177, 383730665582,
  387258486055, 390746790851, 394195948255, 397606411045, 400978673207, 404313449724,
  407611399440, 410873001416, 414098610122, 417288758003, 420443928690, 423564509991,
  426650916287, 429703518790, 432722748974, 435708925780, 438662490294, 441090668598,
  443966736618, 446628168991, 449309110441, 451858963966, 454411542010, 456883723291,
  459332585752, 461720087413, 464071286374, 466367476756, 468622985487, 470847722597,
  472993617310, 475144983073, 477233178372, 479229898692, 481189625186, 483135232378,
  485017025090, 486858072054, 488676038629, 490432286735, 492190959791, 493849886763,
  495526914590, 497181936802, 498811967313, 500431548069, 502026147595, 503604680385,
  505168260986, 506707742620, 508237271085, 509738960349, 511228764912, 512700128927,
  514151114582, 515589210976, 517003099594, 518401736155, 519788108315, 521147305081,
  522496052287, 523824690452, 525135571785, 526431005324, 527708741712, 528966292446,
  530213417965, 531435269092, 532644205523, 533837016015, 535010808273, 536166462101,
  537315101967, 538430991338, 539544193900, 540627112401, 541682247522, 542705775224,
  543701116761, 544669148341, 545610648868, 546526353324, 547441437179, 548341868326,
  549242025469, 550112465299, 550960262166, 551780953871, 552601455852, 553397657738,
  554179143652, 554926033590, 555682430621, 556393094751, 557102618412, 557782110735,
  558462607549, 559103607190, 559746690705, 560350520355, 560955707802, 561530718846,
  562095950838, 562644932119, 563175341964, 563683568794, 564173400830, 564654948770,
  565117424750, 565562818476, 565987271400, 566397516510, 566789580287, 567159982982,
  567515241237, 567849189313, 568173055368, 568474845570, 568770331208, 569042970636,
  569305553021, 569540830084, 569768693090, 569975212035, 570168486174, 570342322967,
  570508419326, 570653963287, 570786161578, 570894618479, 570997952980, 571079690676,
  571151517610, 571201546186, 571238229101, 571255256809, 571259354016]

def level (j : ℕ) : ℕ := levels.getD (min j (400-j) - 4) 0

def checkKnot (j : ℕ) : Bool :=
  decide (0 < level j ∧ (400*100000*level j)^2 < (114254*10^12)^2*j*(400-j))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem grid_check : (List.range' 4 393).all checkKnot = true := by decide +kernel

def knot (j : ℕ) : ℝ := (level j : ℝ)/10^12

def coordinate (j : ℕ) : ℝ := (j:ℝ)/400

lemma knot_sq {j : ℕ} (hl : 4 ≤ j) (hu : j ≤ 396) :
    0 < knot j ∧ (knot j)^2 < 1.14254^2 * (coordinate j * (1-coordinate j)) := by
  have hj : j ∈ List.range' 4 393 := List.mem_range'.mpr ⟨j-4, by omega, by omega⟩
  have h := List.all_eq_true.mp grid_check j hj
  unfold checkKnot at h
  obtain ⟨ha,hb⟩ := of_decide_eq_true h
  have h' : ((400:ℝ)*100000*(level j:ℝ))^2 < (114254*10^12)^2*(j:ℝ)*((400-j:ℕ):ℝ) := by
    exact_mod_cast hb
  rw [Nat.cast_sub (by omega : j ≤ 400)] at h'
  push_cast at h'
  unfold knot coordinate
  exact ⟨by positivity, by linarith only [h']⟩

def mix (a b t : ℝ) := (1-t)*a+t*b

/-- Squaring makes both interpolation errors nonnegative squares. -/
theorem profile_upper {j : ℕ} (hl : 4 ≤ j) (hu : j < 396) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let x := mix (coordinate j) (coordinate (j+1)) t
    let f := mix (knot j) (knot (j+1)) t
    0 < f ∧ f < 1.14254 * √(x*(1-x)) := by
  intro x f
  obtain ⟨ha,ha'⟩ := knot_sq hl hu.le
  obtain ⟨hb,hb'⟩ := knot_sq (j := j+1) (by omega) (by omega)
  have hlin : ∀ a b : ℝ, 0 < a → 0 < b → 0 < mix a b t := by
    intro a b h1 h2
    unfold mix
    rcases ht.eq_or_lt with h|h
    · simpa [← h] using h1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht') h1.le) (mul_pos h h2)
  have hpos : 0 < f := hlin _ _ ha hb
  have hc := hlin _ _ (sub_pos.mpr ha') (sub_pos.mpr hb')
  have hw := mul_nonneg (sub_nonneg.mpr ht') ht
  have hs := mul_nonneg hw (sq_nonneg (knot j - knot (j+1)))
  have hv := mul_nonneg hw (sq_nonneg (coordinate j - coordinate (j+1)))
  have hsq : f^2 < 1.14254^2 * (x*(1-x)) := by
    unfold f x mix
    unfold mix at hc
    linarith only [hc,hs,hv]
  have hx : 0 ≤ x*(1-x) := by linarith only [hsq, sq_nonneg f]
  refine ⟨hpos, (sq_lt_sq₀ hpos.le (by positivity)).mp ?_⟩
  rw [mul_pow, Real.sq_sqrt hx]
  exact hsq

theorem base_diagonal : (1.14254:ℝ) < log 3.135 := by
  have h := Real.sum_range_le_log_div (x := 227/1027) (by norm_num) (by norm_num) 4
  rw [show (1+(227:ℝ)/1027)/(1-227/1027) = 3.135/2 by norm_num,
    Real.log_div (by norm_num) (by norm_num)] at h
  norm_num [Finset.sum_range_succ] at h
  linarith [Real.log_two_gt_d9]

theorem base_off_diagonal : (1.14254:ℝ)*√0.924 < log 3 := by
  have h : √(0.924:ℝ) < 0.96125 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith [Real.log_three_gt_d9]

end Overlaps.Bounds
