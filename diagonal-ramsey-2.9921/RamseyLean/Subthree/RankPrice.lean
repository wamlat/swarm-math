import Subthree.GammaTangent
import Subthree.TailGrid
import Subthree.Tariff

/-! The two finite ranges in the cost test. For small ranks the
tangent inequality holds at any positive witness. For all larger
ranks, use a single mesh of 128 intervals at each test point. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory Filter Finset Numeric

open Set

def scale (m : ℕ) := √(2 / (m:ℝ))
abbrev Family := ∀ m : ℕ, 0 < m → GammaData (scale m)

lemma scale_sq {m : ℕ} (hm : 0 < m) : (scale m)^2 = 2 / (m:ℝ) :=
  Real.sq_sqrt (by positivity)

lemma large {m : ℕ} (hm : 128 ≤ m) : scale m ≤ 1/8 := by
  have hh : (128:ℝ) ≤ m := by exact_mod_cast hm
  rw [scale,Real.sqrt_le_iff]
  exact ⟨by norm_num,(div_le_iff₀ (by linarith : 0 < (m:ℝ))).mpr (by linarith)⟩

namespace Point
variable (x : Point)

/-- The radius b is tested at scale a. -/
def Fits (a b : ℝ) := x.t.v*b < 1 ∧ f (x.t.v*b) ≤ x.k.v*a^2

lemma smaller {a b c : ℝ} (hc : 0 ≤ c) (h : c ≤ b) (hf : x.Fits a b) :
    x.Fits a c := by
  have hu := mul_le_mul_of_nonneg_left h x.t.nn
  exact ⟨hu.trans_lt hf.1,(f_mono (mul_nonneg x.t.nn hc) hu hf.1).trans hf.2⟩

lemma shrink {a v b : ℝ} (ha : 0 < a) (hv : a ≤ v) (hb : 0 ≤ b)
    (hf : x.Fits v (v*b)) : x.Fits a (a*b) := by
  have h := ha.trans_le hv
  have hl := div_le_one h |>.mpr hv
  have hn := div_nonneg ha.le h.le
  have hu := mul_nonneg x.t.nn (mul_nonneg h.le hb)
  have he : x.t.v*(a*b) = a/v * (x.t.v*(v*b)) := by field_simp
  unfold Fits
  rw [he]
  refine ⟨(mul_le_of_le_one_left hu hl).trans_lt hf.1,
    ((f_scale hu hf.1 hn hl).trans (mul_le_mul_of_nonneg_left hf.2 (sq_nonneg _))).trans_eq ?_⟩
  field_simp

def Small (g : Family) := ∀ (m : ℕ) (hm : 0 < m), m < 128 →
    ∃ y : ℝ, 0 < y ∧ x.Fits (scale m) ((g m hm).line x.p.v y / x.p.v)

def Tail (b : Bell) := ∀ i < 128, x.Fits (Mesh.hi i) (Mesh.hi i * Mesh.bound b x.p.v i)

def AllRanks (g : Family) := ∀ (m : ℕ) (hm : 0 < m),
    x.Fits (scale m) ((g m hm).theta x.p.v)

theorem reduce {b : Bell} {g : Family} (hp : x.p.v ∈ Ioo (0:ℝ) 1)
    (hs : x.Small g) (ht : x.Tail b) : x.AllRanks g := by
  intro m hm
  let u := g m hm
  have hz := u.theta_pos hp
  rcases lt_or_ge m 128 with h|h
  · obtain ⟨y,hy,hc⟩ := hs m hm h
    exact x.smaller hz.le (u.tangent hp hy) hc
  · have ha := large h
    obtain ⟨i,hi,hl,hr⟩ := Mesh.cover u.pos.le ha
    have hb := Mesh.ratio b u ha hp hl hr
    have hh := (div_nonneg hz.le u.pos.le).trans hb
    exact x.smaller hz.le ((div_le_iff₀ u.pos).mp hb |>.trans_eq (mul_comm _ _))
      (x.shrink u.pos hr hh (ht i hi))

theorem price {g : Family} (ht : x.AllRanks g) {m : ℕ} (hm : 0 < m) :
    m/2*f (x.t.v*(g m hm).theta x.p.v) ≤ x.k.v := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  refine (mul_le_mul_of_nonneg_left (ht m hm).2 (half_pos hp).le).trans_eq ?_
  rw [scale_sq hm]
  field_simp

end Point
end Subthree.Regular
