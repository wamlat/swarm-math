import Subthree.TruncateImage

/-! Advance the approximation through one graph operator with a cutoff one power larger. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

variable {ρ : Weights I} {Y : I → W → ℝ} {Z : I → V → ℝ} {t D H : ℝ}

theorem Approx.advance (hy : Approx ρ μ Y t u C) (ht : 1 ≤ t)
    (hu : 0 < u) (hh : u ≤ t^2) (ha : 0 < a)
    (h : Weighted.Tests ν μ (Weighted.flip T) a H)
    (hb : 0 ≤ b) (ho : Weighted.Op μ ν T b) :
    Approx ρ ν (Weighted.comp μ Y T) t (u*t) (√b*C + √(Weighted.momentBound a H 12)) := by
  obtain ⟨Y',hy',hc⟩ := hy
  obtain ⟨Z',hz',hd⟩ := truncate_image ht hu hh hy' ha h ρ
  have hp := zero_lt_one.trans_le ht
  refine ⟨Z',hz',?_⟩
  apply (mul_le_mul_of_nonneg_left
    (norm_sub_le_norm_sub_add_norm_sub _ (encode ρ ν (Weighted.comp μ Y' T)) _)
    (by positivity : 0 ≤ t^3)).trans
  rw [mul_add]
  apply add_le_add _ hd
  rw [encode_comp,encode_comp,← Matrix.sub_mul]
  apply (mul_le_mul_of_nonneg_left
    (Op.right (encode_op ho hb) (Real.sqrt_nonneg _) _) (by positivity : 0 ≤ t^3)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg _)

lemma Approx.shrink (h : Approx ρ μ Y t u C) (ht : 0 ≤ t) {r : ℝ}
    (hr : 0 ≤ r) (hl : r ≤ 1) : Approx ρ μ (fun i j => r*Y i j) t u C := by
  obtain ⟨Y',hy,hc⟩ := h
  refine ⟨fun i j => r*Y' i j,fun i j => ?_,?_⟩
  · rw [abs_mul,abs_of_nonneg hr]
    exact (mul_le_of_le_one_left (abs_nonneg _) hl).trans (hy i j)
  rw [encode_smul,encode_smul,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hl)
    (pow_nonneg ht _)).trans hc


end Residual

end Subthree.Frob
