import Subthree.MomentCompression

/-! Lift a row vector to its second tensor power. Track the fourth overlap moment exactly. -/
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

def liftTwo (x : W → Vec I) (w : W) : Vec (I × I) :=
  box (Equiv.refl _) (x w) (x w)

omit [Fintype W] in
lemma lift_kernel (x : W → Vec I) (i j : W) :
    kernel (liftTwo x) i j = kernel x i j ^ 2 := by
  rw [kernel,liftTwo,liftTwo,box_inner,kernel,sq]

omit [Fintype I] in
lemma lift_analysis (μ : Weights W) (x : W → Vec I) :
    analysis μ (liftTwo x) = Quad.features μ x x := rfl

lemma lift_moment (μ : Weights W) (x : W → Vec I) :
    ‖(Quad.features μ x x)ᵀ * Quad.features μ x x‖^2 =
      μ.avg (fun i j => kernel x i j ^ 4) := by
  rw [← gram_norm,← lift_analysis,analysis_left,encode_norm,Mixed.err,Weights.avg_rows]
  simp only [lift_kernel,← pow_mul]

omit [Fintype J] in
lemma analysis_map (μ : Weights W) (x : W → Vec I) (B : Matrix J I ℝ) :
    analysis μ (fun i => B*x i) = analysis μ x * Bᵀ := by
  ext i j
  simp only [analysis,rows,Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply,
    mul_sum,mul_assoc,mul_comm (B j _) (x i _ ())]


end Residual

end Subthree.Frob
