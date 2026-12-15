import Subthree.UnequalRanks

/-! Every two-slot realization factors through the same quadratic feature space by a contraction. -/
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

namespace Retain
variable {d q B M ξ ε δ η₁ D : ℝ}
  {X : Matrix I J ℝ} {Y : Matrix J K ℝ} {A : Matrix I J ℝ} {Z : Matrix K L ℝ}

variable {A B C₀ D₀ : Type}
  {ι κ : D₀ → Type}

lemma two_slot_gram [Fintype A] [DecidableEq A] (ha : Fintype.card A = 2)
    (μ : Weights W) (x : W → Vec I) :
    ∃ P : Matrix (A → I) (I × I) ℝ, Op P 1 ∧
      flat (glue (side A) I) (moment μ (copiesOf (A ⊕ A) x) (fun _ => 1)) =
        P * Band.secondMoment μ x * Pᵀ := by
  have he : kernel (liftTwo x) = kernel (copiesOf A x) := by
    funext i j
    rw [lift_kernel]
    simp only [kernel,copiesOf,word_power,ha]
  have hp : (Matrix.of (kernel (liftTwo x)) - Matrix.of (kernel (copiesOf A x))).PosSemidef := by
    rw [he,sub_self]
    exact Matrix.PosSemidef.zero
  obtain ⟨P,ho,hh⟩ := contraction hp
  have hv : analysis μ (copiesOf A x) = Quad.features μ x x * Pᵀ := by
    rw [← lift_analysis,← analysis_map]
    exact congrArg (analysis μ) (funext hh).symm
  refine ⟨P,ho,?_⟩
  rw [side,unit_gram,hv,Matrix.transpose_mul,Matrix.transpose_transpose,Band.secondMoment]
  simp only [Matrix.mul_assoc]

end Retain

end Residual

end Subthree.Frob
