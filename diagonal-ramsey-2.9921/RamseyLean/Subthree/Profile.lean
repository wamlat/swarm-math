import Overlaps.Ramsey

/-! The profile in §58, with knots read in trillionths. The interpolation,
support estimates and the argument at a crossing adapt Overlaps.Polygon and
Overlaps.Slope. Only the geometry is shared with the earlier certificate. -/
noncomputable section
namespace Subthree
open Overlaps Overlaps.Bounds Real

def ordinates : List ℕ := [
  56051534355, 64858816460, 73683382352, 82446810027, 91021985419, 99377092537,
  107512665900, 115436682958, 123157477390, 130684772863, 138031079531, 145206961965,
  152223936895, 159090081809, 165814438002, 172405471128, 178869607351, 185213277562,
  191442446749, 197562088038, 203576996714, 209491755122, 215310189455, 221036000255,
  226673526972, 232224957705, 237660086649, 242988693884, 248218763833, 253356960496,
  258408950402, 263379625766, 268273264869, 273093651848, 277844163069, 282527836200,
  287157309092, 291719085040, 296216505695, 300652600945, 305030122141, 309351875273,
  313619309440, 317833696137, 321996295115, 326107693901, 330174239286, 334189574967,
  338155578571, 342073516029, 345944706154, 349769153725, 353547726358, 357281903152,
  360977069210, 364627757146, 368235498499, 371801129447, 375325731233, 378809276356,
  382253811260, 385662520595, 389032669820, 392363123004, 395655150220, 398909548488,
  402126554888, 405308283626, 408453530592, 410549928502, 412384528304, 414136895448,
  415776266989, 417568069001, 419388070359, 421099084129, 422724135484, 424450422641,
  426097632843, 427901335330, 430019302586, 432275602199, 434516751007, 436772103803,
  438989628014, 441299906961, 443472454572, 445651556058, 447926362414, 449997237540,
  452055753120, 454158567936, 456251340652, 458244319576, 460251102449, 462207784797,
  464206733983, 466114060769, 468004214497, 469863785494, 471708211061, 473571426889,
  475406866073, 477166974317, 478916456905, 480595101412, 482276029406, 483936879822,
  485559791040, 487178106569, 488767133976, 490377869036, 491916272636, 493407381368,
  494895603491, 496354996790, 497808644437, 499222756907, 500632204882, 502052461814,
  503420135417, 504777284914, 506119060339, 507432881509, 508701589699, 510019801201,
  511274918308, 512459394257, 513626999926, 514900398889, 516028872639, 517198513529,
  518339733166, 519460575300, 520549229089, 521684257811, 522733195896, 523791413258,
  524779796033, 525795723641, 526725325150, 527697418174, 528651370447, 529499642875,
  530291613690, 531184114614, 532020718861, 532806291603, 533516931711, 534323087633,
  535030102868, 535727030960, 536403263589, 537051483535, 537659719439, 538225239024,
  538749043815, 539188827061, 539679704555, 540328519300, 540724797426, 541408490767,
  541837625583, 542286042403, 542703935969, 543157085027, 543489765437, 543882731513,
  544146304407, 544559437347, 544828983154, 545130752742, 545607875555, 545803994610,
  545911826323, 546164350449, 546405969172, 546581666477, 546783074959, 546954079735,
  547061168484, 547185151072, 547329469960, 547483066765, 547577145205, 547663644071,
  547776769139, 547954982670, 548038364195, 548062716388, 548110550243, 548112274421,
  548150665573, 548119902961, 548068060304, 548086240893, 547979446000]

def value (j : ℕ) := ordinates.getD (min j (400-j) - 4) 0
def height (j : ℕ) := (value j : ℝ) / 10^12
def initial : ℝ := 10100335854 / 10^12
def F (j : ℕ) : ℝ := if j = 0 ∨ j = 400 then initial else height j
def x (j : ℕ) := coordinate j
def indices := 0 :: 400 :: List.range' 4 393
lemma indices_iff {j : ℕ} : j ∈ indices ↔ j = 0 ∨ j = 400 ∨ 4 ≤ j ∧ j ≤ 396 := by
  simp only [indices,List.mem_cons,List.mem_range']
  constructor
  · rintro (h|h|⟨i,hi,rfl⟩) <;> omega
  · rintro (h|h|⟨h,h'⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨j-4,by omega,by omega⟩)

def slope (i : ℕ) := F i + (400-(i:ℝ)) * (F (i+1) - F i)
lemma midpoint : F 200 = 0.547979446 := by
  change (547979446000:ℝ)/10^12 = _
  norm_num

def supports (u a b : ℝ) := ∀ j ∈ indices, u*F j ≤ x j*a + (1-x j)*b
def margin (w u a b c e l f : ℝ) :=
  (1+w+u)*f - ((1-l)*(a+e) + l*(b+c))

/-- Divide w and both prices by the first column mass, so μ₁=1. -/
structure Setting where
  w : ℝ
  u : ℝ
  hw : 0 < w
  hu : 0 ≤ u

structure Plan (s : Setting) where
  p : ℝ
  z : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  e : ℝ
  hp : 0 < p
  hp' : p < 1
  hz : 0 < z
  hz' : z < 1
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  he : 0 ≤ e
  sup1 : supports 1 a b
  sup2 : supports s.u c e

namespace Plan
variable {s : Setting} (P : Plan s)
def fits (d : ℝ) := P.p < d ∧ (0 < s.u → P.z < 1-d)
def slack (l f : ℝ) := margin s.w s.u P.a P.b P.c P.e l f
def ends (i : ℕ) := 0 < P.slack (x i) (F i) ∧ 0 < P.slack (x (i+1)) (F (i+1))
end Plan

namespace Plan
variable {s : Setting} {P : Plan s} {v : ℝ}

lemma inside {i : ℕ} (a : P.ends i) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    0 < P.slack (mix (x i) (x (i+1)) v) (mix (F i) (F (i+1)) v) := by
  have h := Overlaps.Cert.mix_pos hv hv' a.1 a.2
  unfold slack margin mix at h ⊢
  linarith only [h]

end Plan

def core (k l i : ℕ) :=
  4 ≤ i ∧ i < 200 ∧ i*(k+l) ≤ 400*l ∧ 400*l ≤ (i+1)*(k+l)

def offset (i k l : ℕ) : ℝ := 400*l - i*((k:ℝ)+l)

def line (i k l : ℕ) :=
  ((k:ℝ)+l)*F i + offset i k l * (F (i+1)-F i)

def firstLine (k l : ℕ) :=
  ((k:ℝ)+l)*F 0 + (100:ℝ)*l*(F 4-F 0)

def Track (k l : ℕ) (g : ℝ) :=
  (100*l ≤ k+l ∧ g = firstLine k l) ∨ ∃ i, core k l i ∧ g = line i k l

lemma find_core {k l : ℕ} (hl : l ≤ k) (hn : 0 < k+l) (he : k+l ≤ 100*l) :
    ∃ i, core k l i := by
  let i := min (400*l/(k+l)) 199
  have ha : 4 ≤ 400*l/(k+l) := (Nat.le_div_iff_mul_le hn).mpr (by omega)
  have hb : 400*l ≤ (400*l/(k+l)+1)*(k+l) := by
    have h := Nat.mod_lt (400*l) hn
    have h' := Nat.mod_add_div (400*l) (k+l)
    rw [Nat.add_mul,one_mul,Nat.mul_comm (400*l/(k+l))]
    omega
  refine ⟨i, by unfold i; omega, by unfold i; omega,
    (Nat.le_div_iff_mul_le hn).mp (min_le_left _ _), ?_⟩
  unfold i
  rcases min_choice (400*l/(k+l)) 199 with h|h <;> rw [h]
  · exact hb
  · omega

lemma track_exists {k l : ℕ} (hl : l ≤ k) : ∃ g, Track k l g := by
  rcases le_or_gt (100*l) (k+l) with h|h
  · exact ⟨_,.inl ⟨h,rfl⟩⟩
  obtain ⟨i,hi⟩ := find_core hl (by omega) h.le
  exact ⟨_,.inr ⟨i,hi,rfl⟩⟩

lemma F_knot {i : ℕ} (h : 4 ≤ i) (h' : i ≤ 396) : F i = height i := by
  rw [F,ite_eq_right (by omega)]

lemma F_zero : F 0 = initial := by simp [F]

lemma F_symm {i : ℕ} (hi : i ≤ 400) : F (400-i) = F i := by
  unfold F height value
  rw [show 400-(400-i) = i by omega,min_comm]
  simp only [show (400-i = 0 ∨ 400-i = 400) ↔
    (i = 0 ∨ i = 400) by omega]

lemma x_symm {i : ℕ} (hi : i ≤ 400) : x (400-i) = 1-x i := by
  unfold x coordinate
  rw [Nat.cast_sub hi]
  push_cast
  ring

lemma supports.swap {u a b : ℝ} (h : supports u a b) : supports u b a := by
  intro j hj
  rw [indices_iff] at hj
  have h400 : j ≤ 400 := by omega
  have ha := h (400-j) (indices_iff.mpr (by omega))
  rw [F_symm h400,x_symm h400] at ha
  linarith only [ha]

lemma core.offset_range {k l i : ℕ} (h : core k l i) :
    0 ≤ offset i k l ∧ offset i k l ≤ (k:ℝ)+l := by
  have h1 : (i:ℝ)*((k:ℝ)+l) ≤ 400*l := by exact_mod_cast h.2.2.1
  have h2 : 400*(l:ℝ) ≤ ((i:ℝ)+1)*((k:ℝ)+l) := by exact_mod_cast h.2.2.2
  unfold offset
  constructor <;> linarith only [h1,h2]

lemma core.coords {k l i : ℕ} (h : core k l i) (hn : 0 < (k:ℝ)+l) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      ((k:ℝ)+l)*mix (x i) (x (i+1)) t = l ∧
      ((k:ℝ)+l)*mix (F i) (F (i+1)) t = line i k l := by
  obtain ⟨a,b⟩ := h.offset_range
  refine ⟨offset i k l / (k+l),div_nonneg a hn.le,(div_le_one hn).mpr b,?_,?_⟩
  · unfold x coordinate mix offset
    push_cast
    field_simp
    ring
  · unfold mix line
    field_simp
    ring

lemma Track.support {k l : ℕ} {g u a b : ℝ} (h : Track k l g) (hab : supports u a b) :
    u*g ≤ a*l + b*k := by
  rcases h with ⟨hl,rfl⟩|⟨i,h,rfl⟩
  · have h0 := hab 0 (indices_iff.mpr (by omega))
    have h4 := hab 4 (indices_iff.mpr (by omega))
    have hs : 100*(l:ℝ) ≤ (k:ℝ)+l := by exact_mod_cast hl
    unfold x coordinate at h0 h4
    norm_num at h0 h4
    unfold firstLine
    linarith only [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hs),
      mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg l)]
  · have hi := h.1
    have hi' := h.2.1
    have h1 := hab i (indices_iff.mpr (by omega))
    have h2 := hab (i+1) (indices_iff.mpr (by omega))
    have h3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr h.offset_range.2)
    have h4 := mul_le_mul_of_nonneg_left h2 h.offset_range.1
    unfold x coordinate offset at h3 h4
    push_cast at h3 h4
    unfold line offset
    linarith only [h3,h4]

lemma Track.nn {k l : ℕ} {g : ℝ} (h : Track k l g) : 0 ≤ g := by
  have hf (j : ℕ) : 0 ≤ F j := by unfold F initial height; split <;> positivity
  rcases h with ⟨hl,rfl⟩|⟨i,h,rfl⟩
  · have hs : 100*(l:ℝ) ≤ (k:ℝ)+l := by exact_mod_cast hl
    unfold firstLine
    linarith only [mul_nonneg (sub_nonneg.mpr hs) (hf 0),mul_nonneg (Nat.cast_nonneg l) (hf 4)]
  · unfold line
    linarith only [mul_nonneg (sub_nonneg.mpr h.offset_range.2) (hf i),
      mul_nonneg h.offset_range.1 (hf (i+1))]

lemma line_step {l : ℕ} (hl : 0 < l) (i k : ℕ) :
    line i k l - line i k (l-1) = slope i := by
  unfold line offset slope
  rw [Nat.cast_sub hl,Nat.cast_one]
  ring

lemma reflected_inside {s : Setting} {P : Plan s} {i : ℕ} (hi : i < 200) (h : P.ends (399-i))
    {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    0 < P.slack (1-mix (x i) (x (i+1)) v) (mix (F i) (F (i+1)) v) := by
  have he := P.inside h (sub_nonneg.mpr hv') (show 1-v ≤ 1 by linarith)
  rw [show 399-i+1 = 400-i by omega,show 399-i = 400-(i+1) by omega,
    x_symm (by omega : i+1 ≤ 400),x_symm (by omega : i ≤ 400),
    F_symm (by omega : i+1 ≤ 400),F_symm (by omega : i ≤ 400)] at he
  rw [show 1-mix (x i) (x (i+1)) v = mix (1-x (i+1)) (1-x i) (1-v) by unfold mix;ring,
      show mix (F i) (F (i+1)) v = mix (F (i+1)) (F i) (1-v) by unfold mix;ring]
  exact he


lemma first_segment_new {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/100) :
    binary x < mix initial (height 4) (100*x) := by
  have he : height 4 = (56051534355:ℝ)/10^12 := by rfl
  have h1 : log (100/99) < initial := by unfold initial; linarith only [log99]
  have h2 : (1/100)*log 100 + (99/100)*log (100/99) < height 4 := by
    rw [he]
    linarith only [log99,log100]
  have h := binary_tangent hx (show x ≤ 1 by linarith)
  unfold mix
  rcases hx.eq_or_lt with h0|h0
  · rw [← h0] at h ⊢
    linarith only [h,h1]
  have h3 := mul_le_mul_of_nonneg_left h1.le (show 0 ≤ 1-100*x by linarith)
  have h4 := mul_lt_mul_of_pos_left h2 (show 0 < 100*x by positivity)
  linarith only [h,h3,h4]

structure Anchor (k l i : ℕ) (g : ℝ) : Prop where
  atPoint : ∃ l' : ℕ, core k l' i ∧ l' ≤ l ∧ l ≤ l'+1 ∧
    line i k l' + slope i * ((l:ℝ)-l') ≤ g

lemma core.anchor {k l i : ℕ} (h : core k l i) : Anchor k l i (line i k l) :=
  ⟨l,h,le_rfl,by omega,by simp⟩

lemma jump (k l i : ℕ) :
    line (i+1) k l - line i k l =
      offset (i+1) k l * (F (i+1+1) - F (i+1) - (F (i+1) - F i)) := by
  unfold line offset
  push_cast
  ring

lemma at_first {k l : ℕ} (h : 400*l < 4*(k+l)) : firstLine k l ≤ line 4 k l := by
  have ht : 400*(l:ℝ) < 4*((k:ℝ)+l) := by exact_mod_cast h
  have hv : F 4 = (56051534355:ℝ)/10^12 := by rw [F_knot (by decide) (by decide)];rfl
  have hv' : F 5 = (64858816460:ℝ)/10^12 := by rw [F_knot (by decide) (by decide)];rfl
  unfold firstLine line offset
  rw [F_zero,hv,show 4+1=(5:ℕ) from rfl,hv']
  unfold initial
  push_cast
  linarith only [ht]

theorem slope_selection {k l i : ℕ} (h : core k l i) (hl : 0 < l) (hn : 401 ≤ k+l) :
    ∃ g' : ℝ, Track k (l-1) g' ∧
      ∃ j, Anchor k l j (line i k l) ∧ slope j ≤ line i k l - g' := by
  obtain ⟨hi,hi',h1,h2⟩ := h
  have hcore : core k l i := ⟨hi,hi',h1,h2⟩
  have hmul (a : ℕ) : a*(k+l) = a*(k+(l-1))+a := by
    rw [show k+l = k+(l-1)+1 by omega,Nat.mul_add,Nat.mul_one]
  have hu : 400*(l-1) ≤ (i+1)*(k+(l-1)) := by rw [hmul] at h2; omega
  rcases le_or_gt (i*(k+(l-1))) (400*(l-1)) with hp|hp
  · exact ⟨_,Or.inr ⟨i,⟨hi,hi',hp,hu⟩,rfl⟩,i,hcore.anchor,(line_step hl i k).symm.le⟩
  rcases hi.eq_or_lt with rfl|hi
  · refine ⟨firstLine k (l-1),Or.inl ⟨by omega,rfl⟩,4,hcore.anchor,?_⟩
    rw [← line_step hl 4 k]
    exact sub_le_sub_left (at_first hp) _
  cases i with
  | zero => omega
  | succ j =>
    have hprev : core k (l-1) j := by
      rw [hmul, Nat.add_mul, one_mul] at h1
      exact ⟨by omega,by omega,by omega,hp.le⟩
    refine ⟨line j k (l-1),Or.inr ⟨j,hprev,rfl⟩,?_⟩
    rcases le_or_gt (slope (j+1)) (line (j+1) k l - line j k (l-1)) with hgood|hbad
    · exact ⟨j+1,hcore.anchor,hgood⟩
    have hneg : offset (j+1) k (l-1) < 0 := by
      unfold offset
      exact sub_neg.mpr (by exact_mod_cast hp)
    have hd : line (j+1) k (l-1) - line j k (l-1) < 0 := by
      linarith only [line_step hl (j+1) k,hbad]
    rw [jump] at hd
    have he : 0 < F (j+1+1) - F (j+1) - (F (j+1) - F j) := by
      by_contra! hh
      exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hneg.le hh)) hd
    have hj : line j k l ≤ line (j+1) k l := sub_nonneg.mp
      ((jump k l j).symm ▸ mul_nonneg hcore.offset_range.1 he.le)
    have hs : slope j ≤ line (j+1) k l - line j k (l-1) := by
      linarith only [hj,line_step hl j k]
    refine ⟨j,⟨l-1,hprev,by omega,by omega,?_⟩,hs⟩
    rw [Nat.cast_sub hl,Nat.cast_one]
    linarith only [hs]

end Subthree
