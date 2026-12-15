import Subthree.RotateBlocks

/-! Stack weighted row maps so that their average squared norm becomes a single squared norm. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open Tensor Overlaps Coupling

variable {I J K L W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : V → Vec J}
  {Z : Matrix L K ℝ} {a b c d : ℝ} {e : I × J ≃ K}

def stack (μ : Weights W) (F : W → Matrix J I ℝ) : Matrix (W × J) I ℝ :=
  Matrix.of fun p i => √(μ.mass p.1) * F p.1 p.2 i

omit [Fintype J] in
lemma stack_apply (μ : Weights W) (F : W → Matrix J I ℝ) (v : Vec I) (w : W) (j : J) :
    (stack μ F*v) (w,j) () = √(μ.mass w)*(F w*v) j () := by
  simp only [Matrix.mul_apply,stack,Matrix.of_apply,mul_sum,mul_assoc]

lemma stack_norm (μ : Weights W) (F : W → Matrix J I ℝ) (v : Vec I) :
    ‖stack μ F*v‖^2 = μ.mean (fun w => ‖F w*v‖^2) := by
  rw [squares,Fintype.sum_prod_type,Weights.mean]
  apply sum_congr rfl
  intro w _
  simp only [squares,stack_apply,mul_pow,Real.sq_sqrt (μ.nonneg w),mul_sum]

lemma stack_box (μ : Weights W) (x : W → Vec I)
    (Z : Matrix L K ℝ) (e : I × J ≃ K) (v : Vec J) :
    ‖stack μ (fun w => fixLeft Z e (x w))*v‖^2 =
      μ.mean (fun w => ‖Z*Tensor.box e (x w) v‖^2) := by
  simp only [stack_norm,fix_action]

end Slots

end Subthree.Frob
