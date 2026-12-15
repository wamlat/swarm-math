import Subthree.DimensionFreeTests

/-! A direct sum of two regular observations has a uniform length and fourth moment bound. -/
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

variable {F : Matrix I I ℝ} {G : Matrix J J ℝ}

open Padded (slot)
variable {k l : ℕ}

def stacked (y : W → Vec J) (z : W → Vec K) (i : W) := pairVec (y i) (z i)

omit [Fintype W] in
lemma stacked_kernel (y : W → Vec J) (z : W → Vec K) (i k : W) :
    kernel (stacked y z) i k = kernel y i k + kernel z i k := pair_inner _ _ _ _

lemma fourth_add (x y : ℝ) : (x+y)^4 ≤ 8*(x^4+y^4) := by
  have he : (x+y)^2 ≤ 2*(x^2+y^2) := by linarith only [sq_nonneg (x-y)]
  linarith only [pow_le_pow_left₀ (sq_nonneg _) he 2,sq_nonneg (x^2-y^2)]

lemma stacked_fit (hy : Quad.Fit μ y n C B) (hz : Quad.Fit μ z n D M)
    (hc : 0 ≤ C) (hd : 0 ≤ D) : Quad.Fit μ (stacked y z) n (C+D) (8*(B+M)) := by
  refine ⟨hy.power,fun i => ?_,?_⟩
  · apply le_of_sq_le_sq _ (by positivity)
    rw [stacked,pair_norm]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) (hy.length i) 2,
      pow_le_pow_left₀ (norm_nonneg _) (hz.length i) 2,mul_nonneg hc hd]
  have he (i k : W) : kernel (stacked y z) i k ^ 4 ≤
      8 * (kernel y i k^4 + kernel z i k^4) := by
    rw [stacked_kernel]
    exact fourth_add _ _
  apply (mul_le_mul_of_nonneg_left (μ.avg_mono he) (sq_nonneg _)).trans
  rw [Weights.avg_scale,Weights.avg_add,← mul_assoc,mul_comm (n^2),mul_assoc,mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add hy.fourth hz.fourth) (by norm_num)


end Localize

end Residual

end Subthree.Frob
