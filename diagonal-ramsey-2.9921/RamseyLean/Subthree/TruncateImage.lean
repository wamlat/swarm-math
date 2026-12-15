import Subthree.BoundedApproximation

/-! Exponentially controlled images have bounded approximations after normalizing the source. -/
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

lemma truncate_image (ht : 1 ≤ t) (hu : 0 < u) (hb : u ≤ t^2)
    (hy : ∀ i w, |Y i w| ≤ u) (ha : 0 < a)
    (h : Weighted.Tests ν μ (Weighted.flip T) a H) (ρ : Weights I) :
    Approx ρ ν (Weighted.comp μ Y T) t (u*t) (√(Weighted.momentBound a H 12)) := by
  let g : I → W → ℝ := fun i j => u⁻¹ * Y i j
  have hg (i : I) (w : W) : |g i w| ≤ 1 := by
    rw [show g i w = u⁻¹ * Y i w from rfl,abs_mul,abs_of_pos (inv_pos.mpr hu),inv_mul_le_iff₀ hu,mul_one]
    exact hy i w
  let Z := fun i => Ent.action μ (Weighted.flip T) (g i)
  have he : Weighted.comp μ Y T = fun i y => u*Z i y := by
    funext i y
    simp only [Weighted.comp,Z,Ent.action,Weighted.flip,g,← Weights.mean_scale]
    apply congrArg μ.mean
    funext j
    field_simp
  rw [he]
  apply truncate_scaled ht hu.le hb
  exact ρ.mean_le fun i => Weighted.moment_of_exp ha (h (g i) (hg i)) 12


end Residual

end Subthree.Frob
