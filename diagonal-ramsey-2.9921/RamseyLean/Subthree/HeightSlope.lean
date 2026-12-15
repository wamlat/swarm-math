import Subthree.EarlyStop

/-! At high frequencies a real cumulant has no interior peak in
the scale coordinate. The key polynomial comes from differentiating
the difference from a level, multiplied by the squared scale. -/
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

def Q (z : ℂ) := z.re^2 + z.im^2
def D (z : ℂ) (c : ℝ) := (1-c*z.re)^2 + (c*z.im)^2
def poly (z : ℂ) (t c : ℝ) :=
  z.re^2-z.im^2-c*z.re*Q z - 2*t*D z c

lemma Q_nn (z : ℂ) : 0 ≤ Q z := by unfold Q; positivity

lemma D_pos (hz : z.re ∈ Ico (0:ℝ) 1) (hc : c ≤ 1) : 0 < D z c := by
  have hp := sub_pos.mpr ((mul_le_of_le_one_left hz.1 hc).trans_lt hz.2)
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hp) (sq_nonneg _)

lemma diff (z : ℂ) (t u v : ℝ) : poly z t v - poly z t u =
    (v-u)*(z.re*(4*t-Q z)-2*t*Q z*(u+v)) := by
  unfold poly D Q
  ring

lemma cap (hz : z.re ∈ Ico (0:ℝ) 1) (hy : z.re^2 ≤ 3*z.im^2)
    (hv : v ≤ 1) (hp : 0 < poly z t v) : 4*t < Q z := by
  have he : 2*poly z t v = (Q z-4*t)*D z v + (z.re^2-3*z.im^2) - (v*Q z)^2 := by
    unfold poly D Q
    ring
  by_contra! ht
  linarith only [he,hp,hy,sq_nonneg (v*Q z),
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (D_pos hz hv).le]

lemma no_peak (hz : z.re ∈ Ico (0:ℝ) 1) (hy : z.re^2 ≤ 3*z.im^2)
    (hu : 0 ≤ u) (huv : u < v) (hvw : v < w) (hv : v ≤ 1)
    (ha : poly z t u ≤ 0) (hb : 0 < poly z t v) : 0 < poly z t w := by
  have hp : 0 < poly z t v - poly z t u := sub_pos.mpr (ha.trans_lt hb)
  rw [diff] at hp
  have hs := pos_of_mul_pos_right hp (sub_nonneg.mpr huv.le)
  have hq := Q_nn z
  have ht : t < 0 := by
    by_contra! hn
    have hf := cap hz hy hv hb
    have h₁ := mul_nonpos_of_nonneg_of_nonpos hz.1 (sub_nonpos.mpr hf.le)
    have h₂ : 0 ≤ 2*t*Q z*(u+v) := by have := hu.trans huv.le; positivity
    exact (not_lt_of_ge (sub_nonpos.mpr (h₁.trans h₂))) hs
  apply lt_of_lt_of_le hb
  rw [← sub_nonneg,diff]
  apply mul_nonneg (sub_nonneg.mpr hvw.le)
  apply hs.le.trans
  exact sub_le_sub_left (mul_le_mul_of_nonpos_left
    (add_le_add huv.le hvw.le) (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) ht.le) hq)) _

end Shape

end Cells

end Sampling

end Subthree.Marginal.Extreme
