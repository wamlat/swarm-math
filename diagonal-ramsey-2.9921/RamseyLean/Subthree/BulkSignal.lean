import Subthree.BulkRadiusBounds

/-! Apply the cosine estimate at the column-dependent radius and recover the smoothed square. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Bulk
open _root_.Matrix Rates
variable {I W V : Type} [Fintype I] [Fintype W] [Fintype V]
  {μ σ ρ : Weights W} {ν : Weights V} {L : W → V → ℝ}
  {b c C D M t a h K r : ℝ} {u : W → Vec I} {q : V → Vec I}
  {f : W → ℝ} {g : V → ℝ}

variable {p δ n : ℝ} {γ : Weights V}

variable {e ξ : ℝ} {X Y E : W → V → ℝ} {d : V → ℝ}

def score (σ : Weights W) (ν : Weights V) (L : W → V → ℝ)
    (f : W → ℝ) (g : V → ℝ) (X : W → V → ℝ) :=
  ν.mean (fun y => g y * σ.mean (fun i => f i * (L i y * (X i y)^2)))

def signal (e : ℝ) (u : W → Vec I) (q : V → Vec I) (i : W) (y : V) :=
  smooth (2*√(radius e q y)) ⟪u i,q y⟫

theorem signal_lower (hp : Weighted.Input μ ν L n r p δ c) (hs : Ent.Density σ μ h)
    (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) (ha : 0 < a) (hw : a ≤ σ.mean f)
    (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) 1) (hu : ∀ i, ‖u i‖ ≤ C) (hq : ∀ y, ‖q y‖ ≤ C)
    (he : e ∈ Set.Ioc (0:ℝ) 1) (hm : ν.mean (fun y => ‖q y‖^2) ≤ K*e^2) :
    -Bulk.penalty p δ c h a C K e ≤ score σ ν L f g (signal e u q) := by
  have hb (i) : ‖e⁻¹ • u i‖ ≤ e⁻¹*C := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he.1)]
    exact mul_le_mul_of_nonneg_left (hu i) (inv_pos.mpr he.1).le
  have ht := weighted_cost hp hs hf ha hw (weighted_radius hg hq he.2 he.1)
    (by positivity) (mean_radius hg he.1 hm) hb (direction_le he.1 q)
  unfold Bulk.penalty
  rw [← mul_neg]
  apply (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  rw [← Weights.mean_scale,score]
  apply congrArg ν.mean
  funext y
  simp only [← Weights.mean_scale σ]
  apply congrArg σ.mean
  funext i
  rw [direction_test he.1,signal,smooth_sq _ (radius_pos he.1 _ _)]
  ring


end Bulk

end Subthree
