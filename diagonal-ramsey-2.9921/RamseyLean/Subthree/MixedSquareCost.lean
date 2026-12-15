import Subthree.RemovedCoordinates

/-! Bound a scaled triple test when one quadratic factor has small second Gram moment. -/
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

lemma mixed_fourth (n : ℝ) (x : W → Vec I) (y : W → Vec J) (μ : Weights W) :
    n * μ.avg (fun i j => (kernel x i j * kernel y i j)^2) ≤
      gramMoment μ x 4 + n^2 * gramMoment μ y 4 := by
  rw [gramMoment,gramMoment,← Weights.avg_scale,← Weights.avg_scale,← Weights.avg_add]
  apply μ.avg_mono
  intro i j
  linarith only [sq_nonneg (kernel x i j ^ 2 - n*kernel y i j ^ 2),
    sq_nonneg (kernel x i j ^ 2 + n*kernel y i j ^ 2)]

lemma scaled_triple (hn : 0 < n) (hx : gramMoment μ x 4 ≤ D)
    (hy : n^2*gramMoment μ y 4 ≤ B) (hz : n*gramMoment μ z 2 ≤ M) :
    n*triple μ x y z ≤ √((D+B)*M) := by
  have he : triple μ x y z = triple μ z x y := by
    unfold triple
    exact congrArg μ.avg (funext fun i => funext fun j => by ring)
  rw [he]
  have hh := (mixed_fourth n x y μ).trans (add_le_add hx hy)
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left
    (Quad.Partition.square_cs μ (kernel z) (fun i j => kernel x i j * kernel y i j))
    (sq_nonneg n)).trans
  have hp : 0 ≤ n*μ.avg (fun i j => (kernel x i j * kernel y i j)^2) :=
    mul_nonneg hn.le (by simpa only [gramMoment,product_kernel] using gram_nonneg μ (productRows x y) 2)
  apply le_trans _ (mul_le_mul hh hz (mul_nonneg hn.le (gram_nonneg _ _ _)) (hp.trans hh))
  unfold gramMoment
  exact le_of_eq (by ring)


end Localize

end Residual

end Subthree.Frob
