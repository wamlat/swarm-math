import Subthree.ProjectionGram

/-! Cauchy–Schwarz bounds a mixed third moment by a second moment and two fourth moments. -/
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

def triple (μ : Weights W) (x : W → Vec I) (y : W → Vec J) (z : W → Vec K) :=
  μ.avg (fun i j => kernel x i j * (kernel y i j * kernel z i j))

lemma gram_nonneg (μ : Weights W) (x : W → Vec I) (m : ℕ) : 0 ≤ gramMoment μ x m := by
  rw [← power_square]
  exact sq_nonneg _

lemma fourth_product {z : W → Vec K} (hy : gramMoment μ y 4 ≤ D)
    (hz : gramMoment μ z 4 ≤ D) :
    μ.avg (fun i j => (kernel y i j * kernel z i j)^2) ≤ D := by
  have he (i j : W) : (kernel y i j * kernel z i j)^2 ≤
      (1/2)*(kernel y i j ^ 4 + kernel z i j ^ 4) := by
    nlinarith only [sq_nonneg (kernel y i j ^ 2 - kernel z i j ^ 2)]
  apply (μ.avg_mono he).trans
  rw [Weights.avg_scale,Weights.avg_add]
  unfold gramMoment at hy hz
  linarith only [hy,hz]

lemma triple_bound {z : W → Vec K} {r : ℝ}
    (hx : gramMoment μ x 2 ≤ r^2) (hy : gramMoment μ y 4 ≤ D^2)
    (hz : gramMoment μ z 4 ≤ D^2) (hr : 0 ≤ r) (hd : 0 ≤ D) :
    triple μ x y z ≤ r*D := by
  apply le_of_sq_le_sq _ (mul_nonneg hr hd)
  rw [mul_pow]
  apply (Quad.Partition.square_cs μ (kernel x) (fun i j => kernel y i j * kernel z i j)).trans
  apply mul_le_mul hx (fourth_product hy hz) _ (sq_nonneg _)
  rw [Weights.avg_rows]
  exact μ.mean_nonneg fun _ => μ.mean_nonneg fun _ => sq_nonneg _

end Localize

end Residual

end Subthree.Frob
