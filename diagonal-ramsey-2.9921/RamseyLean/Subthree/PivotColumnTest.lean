import Subthree.PivotCut

/-! Test estimate for products of independent factors using bounded column moments. -/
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

namespace Pivot
open Retain
variable {H G : Type} [Fintype H] [Fintype G]
  {d q B M ξ ε δ η₁ D : ℝ}
  {X : Matrix K W ℝ} {e : I × J ≃ L}

theorem column_test (ht : Top (analysis μ x) r ε) (e : I × J ≃ L)
    (hb : 0 < B) (hx : μ.mean (fun w => ‖x w‖^4) ≤ a)
    (hy : μ.mean (fun w => ‖y w‖^8) ≤ b) :
    Top (analysis μ (paired e x y)) r (2*((a+b)/B^2+B^2*ε)) := by
  have he := (cut_bound μ x y e hb).trans
    (div_le_div_of_nonneg_right (add_le_add hx hy) (sq_nonneg _))
  have hf : Top _ r ((a+b)/B^2) := Top.of_norm he r
  have hg : Top _ r (B^2*ε) := bounded ht e hb (cut_le y hb.le)
  intro _ _ D hd hn
  simpa only [sub_add_cancel] using hf.add hg D hd hn

omit [Fintype I] in
lemma analysis_add (μ : Weights W) (x x' : W → Vec I) :
    analysis μ (fun w => x w + x' w) = analysis μ x + analysis μ x' := by
  ext
  simp [analysis,rows,mul_add]

lemma gram_of_kernel (μ : Weights W) (x : W → Vec I) :
    ‖(analysis μ x)ᵀ * analysis μ x‖^2 = μ.avg (fun i j => kernel x i j ^ 2) := by
  rw [← gram_norm,analysis_left,encode_norm,Mixed.err,Weights.avg_rows]

lemma gram_of_paired (μ : Weights W) (x : W → Vec I) (y : W → Vec J)
    (e : I × J ≃ L) :
    ‖(analysis μ (paired e x y))ᵀ * analysis μ (paired e x y)‖^2 =
      μ.avg (fun i j => (kernel x i j * kernel y i j)^2) := by
  rw [gram_of_kernel]
  simp only [paired,kernel,box_inner]


end Pivot

end Residual

end Subthree.Frob
