import Subthree.JointRegular

/-! Use positivity of all three diagonal tensor moments to isolate a mixed quadratic test. -/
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

lemma triple_nonneg (μ : Weights W) (x : W → Vec I) (y : W → Vec J) (z : W → Vec K) :
    0 ≤ triple μ x y z := by
  simpa only [one_pow,one_mul,form_norm] using sq_nonneg ‖form μ 1 x y z‖

lemma stacked_triple (μ : Weights W) (x : W → Vec I) (y : W → Vec J) (z : W → Vec K) :
    triple μ x (stacked y z) (stacked y z) =
      triple μ x y y + triple μ x z z + 2*triple μ x y z := by
  simp only [triple,← Weights.avg_scale,← Weights.avg_add]
  apply congrArg μ.avg
  funext i j
  rw [stacked_kernel]
  ring

lemma stacked_gain (μ : Weights W) (x : W → Vec I) (y : W → Vec J) (z : W → Vec K) :
    triple μ x y z ≤ triple μ x (stacked y z) (stacked y z) := by
  rw [stacked_triple]
  linarith only [triple_nonneg μ x y y,triple_nonneg μ x y z,triple_nonneg μ x z z]

theorem SquareTest.mixed (h : SquareTest μ x l (C+D) (8*(B+M)) ε)
    (hy : Quad.Fit μ y l C B) (hz : Quad.Fit μ z l D M)
    (hc : 0 ≤ C) (hd : 0 ≤ D) :
    (l:ℝ)*triple μ x y z ≤ ε :=
  (mul_le_mul_of_nonneg_left (stacked_gain _ _ _ _) hy.power.le).trans
    (h _ (stacked_fit hy hz hc hd))


end Localize

end Residual

end Subthree.Frob
