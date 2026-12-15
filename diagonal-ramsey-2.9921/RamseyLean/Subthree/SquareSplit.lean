import Subthree.MixedSquareCost

/-! Telescope the two copies of a kernel in the quadratic test and bound each change. -/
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

lemma split_triple {y' : W → Vec L}
    (he : ∀ i j, kernel y i j = kernel y' i j + kernel z i j)
    (μ : Weights W) (x : W → Vec I) :
    triple μ x y y = triple μ x y' y' + triple μ x y z + triple μ x y' z := by
  rw [triple,triple,triple,triple,← Weights.avg_add,← Weights.avg_add]
  apply congrArg μ.avg
  funext i j
  rw [he]
  ring

lemma thin_fit [DecidableEq J] [DecidableEq W] (s : Spectrum (analysis μ y)ᵀ 1)
    (b : ℝ) (hy : Quad.Fit μ y n C B) :
    Quad.Fit μ (thinRows s b) n C B := by
  have hh : Op (restrictAxes s.p s.d b) 1 := restrictAxes_op _ _ _
  refine ⟨hy.power,fun i => ((hh (y i)).trans_eq (one_mul _)).trans (hy.length i),?_⟩
  exact (mul_le_mul_of_nonneg_left (compressed_moments hh μ y 4) (sq_nonneg n)).trans hy.fourth

theorem thin_error [DecidableEq J] [DecidableEq W] (s : Spectrum (analysis μ y)ᵀ 1)
    (hx : gramMoment μ x 4 ≤ D) (hy : Quad.Fit μ y n C B) (hd : 0 < δ) :
    n*triple μ x y y ≤ n*triple μ x (thinRows s (δ/n)) (thinRows s (δ/n)) +
      2*√((D+B)*(δ*C^2)) := by
  have hn := hy.power
  have hz : n*gramMoment μ (leftover s (δ/n)) 2 ≤ δ*C^2 := by
    exact (mul_le_mul_of_nonneg_left (leftover_moment s (div_pos hd hn) hy.length)
      hn.le).trans_eq (by field_simp)
  rw [split_triple (thin_split s (δ/n)),mul_add,mul_add,add_assoc,two_mul]
  exact add_le_add le_rfl (add_le_add (scaled_triple hn hx hy.fourth hz)
    (scaled_triple hn hx (thin_fit s (δ/n) hy).fourth hz))


end Localize

end Residual

end Subthree.Frob
