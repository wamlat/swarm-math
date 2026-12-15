import Subthree.DividedKernel

/-! Exact secant formulas for H at two or three scales. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

variable {z : ℂ} {a b u t K : ℝ} {l : List ℝ}

lemma mixed_diff (hz : z.re ∈ Ico (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) (hl : Scales l) :
    mixed z (a::l) - mixed z (b::l) = ((a-b:ℝ):ℂ) * mixed z (a::b::l) := by
  unfold mixed
  rw [← intervalIntegral.integral_sub (product_int hz (hl.cons ha)) (product_int hz (hl.cons hb)),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v hv
  rw [Set.uIcc_of_le zero_le_one] at hv
  simp only [product_cons,← mul_sub,← sub_mul,node_difference hz ha hb hv]
  ring

lemma mixed_perm {r : List ℝ} (z : ℂ) (h : l.Perm r) :
    mixed z l = mixed z r := by
  unfold mixed product
  exact intervalIntegral.integral_congr (fun v _ =>
    congrArg (z * ·) (h.map (fun a => node z a v)).prod_eq)

lemma mixed_lip (hz : z.re ∈ Ico (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) (hl : Scales l) (hk : ‖mixed z (a::b::l)‖ ≤ K) :
    ‖mixed z (a::l) - mixed z (b::l)‖ ≤ |a-b| * K := by
  rw [mixed_diff hz ha hb hl,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hk (abs_nonneg _)

lemma H_step (hz : z.re ∈ Ico (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) :
    H z a - H z b = ((a-b:ℝ):ℂ) * mixed z [a,b] := by
  rw [← mixed_one,← mixed_one,mixed_diff hz ha hb empty]

lemma H_chord (hz : z.re ∈ Ico (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) (he : u = blend t a b) :
    H z u - chord t (H z a) (H z b) =
      (-(t*(1-t)*(b-a)^2:ℝ):ℂ)*mixed z [u,b,a] := by
  have hh := H_step hz hu ha
  have hk := H_step hz hb ha
  have hm := mixed_diff hz hu hb (empty.cons ha)
  rw [chord,eq_add_of_sub_eq hh,eq_add_of_sub_eq hk,eq_add_of_sub_eq hm]
  rw [he,blend]
  push_cast
  ring

lemma H_chord_bound (hz : z.re ∈ Ico (0:ℝ) 1) (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (he : u = blend t a b) (hk : ‖mixed z [u,b,a]‖ ≤ K) :
    ‖H z u - chord t (H z a) (H z b)‖ ≤ (b-a)^2*K/4 := by
  have hn := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg (b-a))
  rw [H_chord hz ha hb hu he,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]
  apply (mul_le_mul_of_nonneg_left hk hn).trans
  have hp := (norm_nonneg _).trans hk
  linarith only [mul_le_mul_of_nonneg_right (chord_quarter t) (mul_nonneg (sq_nonneg (b-a)) hp)]


end Cells

end Sampling

end Subthree.Marginal.Extreme
