import Subthree.AdjointCubic

/-! The fourth power sum of a random rectangular matrix and the gain after applying the adjoint. -/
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

def output (A : K → Matrix J I ℝ) (v : Vec I) := applyAll A v * (applyAll A v)ᵀ

def strength (μ : Weights W) (A : K → Matrix J I ℝ) (x : W → Vec I) :=
  μ.mean (fun i => ‖output A (x i)‖^2)

def recovery (μ : Weights W) (A : K → Matrix J I ℝ) (x : W → Vec I) :=
  meanEnergy μ (liftTwo x) ((liftFamily A)ᵀ*liftFamily A)

lemma strength_eq (μ : Weights W) (A : K → Matrix J I ℝ) (x : W → Vec I) :
    strength μ A x = meanEnergy μ (liftTwo x) (liftFamily A) := by
  unfold strength meanEnergy
  apply congrArg μ.mean
  funext i
  rw [← flat_norm (Equiv.refl _) (liftFamily A * liftTwo x i)]
  change ‖output A (x i)‖^2 = ‖Quad.flatten (liftFamily A * liftTwo x i)‖^2
  rw [liftTwo,lift_dyad,output]

lemma recovery_nonneg (μ : Weights W) (A : K → Matrix J I ℝ) (x : W → Vec I) :
    0 ≤ recovery μ A x := μ.mean_nonneg fun _ => sq_nonneg _

lemma strength_cubic (μ : Weights W) (A : K → Matrix J I ℝ) (x : W → Vec I) :
    strength μ A x ^ 3 ≤ gramMoment μ x 4 * ‖liftFamily A‖^2 * recovery μ A x := by
  rw [strength_eq,recovery]
  simpa only [dyad_moment,show 2*2 = 4 by rfl] using
    adjoint_cubic μ (liftTwo x) (liftFamily A)

lemma SplitBounds.recover (h : SplitBounds A n D K₁) (hn : 0 < n) (hd : 0 < D)
    (hm : gramMoment μ x 4 ≤ M) (hM : 0 < M) (hξ : 0 < ξ)
    (hs : n*ξ < strength μ A x) :
    n*(ξ^3/(M*(K₁*D)^2)) < recovery μ A x := by
  have hk := h.pos
  have hl := (strength_cubic μ A x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hm (pow_le_pow_left₀ (norm_nonneg _) h.lift_size 2)
      (sq_nonneg _) hM.le) (recovery_nonneg μ A x))
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ M*(K₁*(n*D))^2 by positivity)
  rw [show M*(K₁*(n*D))^2*(n*(ξ^3/(M*(K₁*D)^2))) = (n*ξ)^3 by field_simp]
  exact (pow_lt_pow_left₀ hs (mul_pos hn hξ).le (by decide)).trans_le hl

end Localize

end Residual

end Subthree.Frob
