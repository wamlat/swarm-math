import Subthree.HeightLevel

/-! A maximum of the real cumulant on a closed scale interval
is attained at an endpoint if the imaginary coordinate is sufficiently
large. This eliminates the need for a separate modulus evaluation. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

namespace Shape
variable {z : ℂ} {a b c d t u v w : ℝ}

lemma nonpositive (hz : z.re ∈ Ico (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1)
    (ht : (H z a).re ≤ t) : gap z t a ≤ 0 := by
  rw [gap_eq hz ha]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr ht)

lemma before (hz : z.re ∈ Ico (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1)
    (ht : (H z a).re ≤ t) : ∃ u ∈ Icc 0 a, poly z t u ≤ 0 := by
  rcases ha.1.eq_or_lt with he|hp
  · subst a
    rw [H_re_zero] at ht
    refine ⟨0,⟨le_rfl,le_rfl⟩,?_⟩
    simp only [poly,D,zero_mul,sub_zero,one_pow,zero_pow (by decide : 2 ≠ 0),add_zero,mul_one]
    linarith only [ht]
  obtain ⟨u,hu,he⟩ := slope hz t le_rfl hp ha.2
  refine ⟨u,Ioo_subset_Icc_self hu,?_⟩
  rw [he,gap_zero,sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (nonpositive hz ha ht)
    (div_nonneg (D_pos hz (hu.2.le.trans ha.2)).le (mul_nonneg hu.1.le (sub_nonneg.mpr hp.le)))

theorem level (hz : z.re ∈ Ico (0:ℝ) 1) (hy : z.re^2 ≤ 3*z.im^2)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hc : c ∈ Icc a b)
    (hl : (H z a).re ≤ t) (hr : (H z b).re ≤ t) : (H z c).re ≤ t := by
  by_contra! hn
  have h₁ := lt_of_le_of_ne hc.1 (fun he => hn.not_ge (he ▸ hl))
  have h₂ := lt_of_le_of_ne hc.2 (fun he => hn.not_ge (he.symm ▸ hr))
  have hp := ha.trans_lt h₁
  have hq := h₂.le.trans hb
  have hu : a ∈ Icc (0:ℝ) 1 := ⟨ha,h₁.le.trans hq⟩
  have hv : b ∈ Icc (0:ℝ) 1 := ⟨hp.le.trans h₂.le,hb⟩
  have hg : 0 < gap z t c := by
    rw [gap_eq hz ⟨hp.le,hq⟩]
    exact mul_pos (sq_pos_of_pos hp) (sub_pos.mpr hn)
  obtain ⟨u,hu₀,he⟩ := before hz hu hl
  obtain ⟨v,hv₀,hf⟩ := slope hz t ha h₁ hq
  obtain ⟨w,hw₀,hi⟩ := slope hz t hp.le h₂ hb
  have hs : 0 < poly z t v := by
    rw [hf]
    exact mul_pos (sub_pos.mpr ((nonpositive hz hu hl).trans_lt hg)) (div_pos
      (D_pos hz (hv₀.2.le.trans hq)) (mul_pos (ha.trans_lt hv₀.1) (sub_pos.mpr h₁)))
  have hj := no_peak hz hy hu₀.1 (hu₀.2.trans_lt hv₀.1) (hv₀.2.trans hw₀.1)
    (hv₀.2.le.trans hq) he hs
  rw [hi] at hj
  exact hj.not_ge (mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr ((nonpositive hz hv hr).trans hg.le))
    (div_pos (D_pos hz (hw₀.2.le.trans hb)) (mul_pos (hp.trans hw₀.1) (sub_pos.mpr h₂))).le)

theorem endpoint (s : Span) (hz : z.re ∈ Ico (0:ℝ) 1) (hy : z.re^2 ≤ 3*z.im^2)
    (hc : c ∈ s.region) :
    (H z c).re ≤ max (H z s.c).re (H z s.d).re :=
  level hz hy s.low s.high hc (le_max_left _ _) (le_max_right _ _)

end Shape

end Cells

end Sampling

end Subthree.Marginal.Extreme
