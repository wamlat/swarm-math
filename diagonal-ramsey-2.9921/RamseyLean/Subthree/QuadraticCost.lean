import Subthree.OutputTrace

/-! Bound the average squared quadratic form on an independent row by two fourth moments. -/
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

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}

variable {A : K → Matrix J I ℝ}

open Ent.Normal
variable {τ : ℝ}

open Quad (vectorize vectorize_norm)
variable {U : Matrix J J ℝ} {X Y : Matrix I I ℝ}

def cost (μ : Weights W) (x : W → Vec I) (X : Matrix I I ℝ) :=
  μ.mean fun i => ⟪x i,X*x i⟫^2

lemma cost_nonneg (μ : Weights W) (x : W → Vec I) (X : Matrix I I ℝ) :
    0 ≤ cost μ x X := μ.mean_nonneg fun _ => sq_nonneg _

lemma cost_mono (μ : Weights W) (x : W → Vec I) (hp : X.PosSemidef)
    (hle : (Y-X).PosSemidef) : cost μ x X ≤ cost μ x Y := by
  apply μ.mean_mono
  intro i
  apply pow_le_pow_left₀ (positive_energy hp _) _ 2
  simpa only [Matrix.sub_mul,inner_sub_right,sub_nonneg] using positive_energy hle (x i)

lemma cost_mean {T : Matrix (J × J) (I × I) ℝ} (ht : Op T b) (hb : 0 < b)
    {f : V → Vec J} (hx : gramMoment μ x 4 ≤ M) (hf : gramMoment ν f 4 ≤ B)
    {R : W → Matrix J J ℝ} (hr : ∀ i, vectorize (R i) = T * prodVec (x i) (x i)) :
    μ.mean (fun i => cost ν f (R i)) ≤ (b^2 * √M) * √B := by
  let d := projectRows T (liftTwo x)
  have he : μ.mean (fun i => cost ν f (R i)) =
      ⟪powerMean μ d 2,powerMean ν (liftTwo f) 2⟫ := by
    rw [power_pair]
    apply congrArg μ.mean
    funext i
    apply congrArg ν.mean
    funext j
    rw [← coord_form,hr]
    rfl
  rw [he]
  apply (inner_le _ _).trans
  apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
  · apply le_of_sq_le_sq _ (by positivity)
    rw [power_square,mul_pow,Real.sq_sqrt ((gram_nonneg _ _ _).trans hx)]
    exact (image_moment ht hb μ (liftTwo x) 2).trans
      (mul_le_mul_of_nonneg_left ((dyad_moment μ x 2).le.trans hx) (sq_nonneg _))
  · apply Real.le_sqrt_of_sq_le
    rw [power_square,dyad_moment]
    exact hf


end Localize

end Residual

end Subthree.Frob
