import Subthree.CubicPole

/-! One normalized factor with absolute scale below two. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate

def simple (σ u : ℝ) := 1/linear σ u

lemma simple_zero (u : ℝ) : simple 0 u = 1 := by simp [simple,linear]

lemma simple_pole {σ : ℝ} (h : σ ≠ 0) : simple σ = pole (1/σ) := by
  ext u
  rw [simple,linear,pole]
  push_cast
  have he : (1:ℂ) + σ*u*Complex.I = σ*(1/σ+(u:ℂ)*Complex.I) := by
    have hh := Complex.ofReal_ne_zero.mpr h
    field_simp
  rw [he]
  simp only [div_eq_mul_inv,mul_inv,one_mul]

lemma simple_bound (σ u : ℝ) : ‖simple σ u‖ ≤ 1 := by
  by_cases h : σ = 0
  · simp [h,simple_zero]
  rw [simple_pole h]
  exact pole_norm (one_div_ne_zero h) _

variable {p s σ : ℝ}

theorem left_expansion (hs : s ∈ Ico (0:ℝ) 1) (hp : 1/2 < p) :
    Expansion (fun u => raw s u / ((p:ℂ)-freq u)) := by
  have hb : 0 ≤ s^3/(p+1/2) := div_nonneg (pow_nonneg hs.1 _) (by linarith)
  exact ⟨0,(1-s)^3,_,le_rfl,halves_tail hp hb (left_coef hs hp)
    (show 0 ≤ s^3/(p+1/2)+0 by simpa using hb) _,left_fraction s hp⟩

theorem right_expansion (hs : s ∈ Ico (0:ℝ) 1) (hp : 1/2 < p) :
    Expansion (fun u => raw s u / ((p:ℂ)+freq u)) := by
  have hb : 0 ≤ s^3/(p-1/2) := div_nonneg (pow_nonneg hs.1 _) (by linarith)
  exact ⟨0,-((1-s)^3),_,le_rfl,halves_tail hp hb le_rfl (right_coef hs hp) _,
    right_fraction s hp⟩

theorem simple_expansion (hs : s ∈ Ico (0:ℝ) 1) (hσ : |σ| < 2) :
    Expansion (fun u => raw s u * simple σ u) := by
  rcases lt_trichotomy σ 0 with hn|rfl|hp
  · have he : 1/2 < 1/(-σ) := by
      rw [lt_div_iff₀ (by linarith)]
      linarith [(abs_lt.mp hσ).1]
    have hh : (fun u => raw s u * simple σ u) =
        (fun u => ((1/(-σ):ℝ):ℂ)*(raw s u / (((1/(-σ):ℝ):ℂ)-freq u))) := by
      funext u
      rw [simple_pole hn.ne,pole,freq,div_neg,Complex.ofReal_neg,← neg_add',div_neg]
      ring
    rw [hh]
    exact (left_expansion hs he).mul (rate_pos he).le
  · simp only [simple_zero,mul_one]
    exact raw_expansion hs
  have he : 1/2 < 1/σ := by
    rw [lt_div_iff₀ hp]
    linarith [(abs_lt.mp hσ).2]
  have hh : (fun u => raw s u * simple σ u) =
      (fun u => ((1/σ:ℝ):ℂ)*(raw s u / (((1/σ:ℝ):ℂ)+freq u))) := by
    funext u
    rw [simple_pole hp.ne',pole,freq]
    ring
  rw [hh]
  exact (right_expansion hs he).mul (rate_pos he).le


end Inverse

end Subthree.Marginal.Extreme
