import Subthree.GridVertices

/-! Uniform range of the true transform. This is used to remove
the signed offset from the packed table at every frequency. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

namespace Values

namespace Series

namespace Vertex

lemma height_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y < 1) : height x ≤ height y := by
  have hp := sub_pos.mpr (h.trans_lt hy)
  have hq := sub_pos.mpr hy
  have he := Real.log_le_sub_one_of_pos (div_pos hq hp)
  rw [Real.log_div hq.ne' hp.ne'] at he
  have hs : (1-y)/(1-x) ≤ x-y+1 := by
    rw [div_le_iff₀ hp]
    linarith only [mul_nonneg hx (sub_nonneg.mpr h)]
  unfold height
  linarith only [he,hs]

lemma small_height {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 7/10) : height x ≤ 3/5 := by
  apply (height_mono hx h (by norm_num)).trans
  have hp : 10/3 ≤ exp (13/10) := by
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 13/10) 4)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have he := Real.log_le_log (by norm_num : (0:ℝ) < 10/3) hp
  rw [Real.log_exp,show (10:ℝ)/3 = (1-7/10)⁻¹ by norm_num,Real.log_inv] at he
  unfold height
  linarith only [he]

lemma large_height {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 7/8) : height x ≤ 3 := by
  apply (height_mono hx h (by norm_num)).trans
  unfold height
  rw [show (1:ℝ)-7/8 = (2^3)⁻¹ by norm_num,Real.log_inv,Real.log_pow,Nat.cast_ofNat]
  linarith only [Real.log_two_lt_d9]

def Grid.Bounded (G : Grid) (a b : ℕ) :=
  a+b ≤ 5*D ∧ (G.s ≤ 400 ∨ a+b ≤ D)

variable {G : Grid} {n k a b c data : ℕ}

lemma Grid.Bounded.allowed (hb : G.Bounded a b) : G.Allowed a b :=
  ⟨hb.1,hb.2.imp_left fun h => h.trans (by decide)⟩

lemma Grid.Bounded.height_le (hb : G.Bounded a b) (hg : G.Valid n) (hk : k ≤ n) :
    (val a + val b)*height (G.axis k).re ≤ 3 := by
  have h := hg.domain hk hb.allowed
  have hx := h.strip.1
  rcases hb.2 with hs|hm
  · have hh : (G.axis k).re ≤ 7/10 := by
      rw [Grid.axis,line_re,base,Grid.param]
      linarith only [show (G.s:ℝ) ≤ 400 by exact_mod_cast hs]
    apply (mul_le_mul h.mass (small_height hx hh) (height_nn h.strip) (by norm_num)).trans
    norm_num
  have hi : val a+val b ≤ 1 := by
    rw [val,val,← add_div,div_le_iff₀ D_pos,one_mul]
    exact_mod_cast hm
  exact (mul_le_of_le_one_left (height_nn h.strip) hi).trans (large_height hx h.high)

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
