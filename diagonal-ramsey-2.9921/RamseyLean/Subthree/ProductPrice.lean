import Subthree.PairParameters

/-! Scaled fourth and eighth moments give the two tests needed for the product array. -/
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

lemma price_eight (hx : gramMoment μ x 8 ≤ D) (hy : n^4*gramMoment μ y 8 ≤ B) :
    n^2 * gramMoment μ (productRows x y) 4 ≤ D+B := by
  apply le_trans _ (add_le_add hx hy)
  rw [gramMoment,gramMoment,gramMoment,← Weights.avg_scale,← Weights.avg_scale,
    ← Weights.avg_add]
  apply μ.avg_mono
  intro i j
  rw [product_kernel]
  linarith only [sq_nonneg (kernel x i j ^ 4 - n^2*kernel y i j ^ 4),
    sq_nonneg (kernel x i j ^ 4 + n^2*kernel y i j ^ 4)]

lemma price_four (hx : gramMoment μ x 4 ≤ D) (hy : n^2*gramMoment μ y 4 ≤ B) :
    n * gramMoment μ (productRows x y) 2 ≤ D+B := by
  simp only [gramMoment,product_kernel]
  exact (mixed_fourth n x y μ).trans (add_le_add hx hy)

lemma product_pair (μ : Weights W) (x : W → Vec I) (y : W → Vec J) (z : W → Vec K) :
    kernelPair μ (productRows x y) z = triple μ x y z := by
  simp only [kernelPair,triple,product_kernel,mul_assoc]

lemma test_product (h : SquareTest μ x l (C+D) (8*(B+M)) ε)
    (hy : Quad.Fit μ y l C B) (hc : 0 ≤ C) (hd : 0 ≤ D) :
    RegularTest μ (productRows x y) l D M ε := by
  intro K _ z hz
  rw [product_pair]
  exact SquareTest.mixed h hy hz hc hd

lemma bounded_second (hn : 0 < n) (hd : 0 ≤ D) (hz : ∀ i, ‖z i‖ ≤ q)
    (hv : Variance μ z (D/n)) :
    n*gramMoment μ z 2 ≤ D*q^2 := by
  have hh := μ.mean_le fun i => pow_le_pow_left₀ (norm_nonneg _) (hz i) 2
  apply (mul_le_mul_of_nonneg_left (gram_variance hv) hn.le).trans
  rw [← mul_assoc,mul_div_cancel₀ _ hn.ne']
  exact mul_le_mul_of_nonneg_left hh hd


end Localize

end Residual

end Subthree.Frob
