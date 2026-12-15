import Subthree.ChaosGaussian

/-! Averaging a Wick polynomial adds the actual covariance to the signed covariance used in its definition. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor Wick
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B D K I J S T : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype K]
  [Fintype I] [Fintype J] [Fintype S] [Fintype T] [DecidableEq A] [DecidableEq B]
  [DecidableEq D] [DecidableEq K] [DecidableEq I] [DecidableEq J]
  {c d : A → A → ℝ}
open MeasureTheory Regular

omit [DecidableEq K] in
theorem shifted_moment (M : Matrix K I ℝ) (t : A → K) (hc : ∀ i j, c i j = c j i) :
    Integrable (fun w => shifted (fun a => (M * Tensor.vec w) (t a) ()) c)
        (Frame.stdLaw I) ∧
      (∫ w, shifted (fun a => (M * Tensor.vec w) (t a) ()) c ∂Frame.stdLaw I) =
        paired (fun a b => (M*Mᵀ) (t a) (t b) + c a b) := by
  have hs (a b : A) : (M*Mᵀ) (t a) (t b) = (M*Mᵀ) (t b) (t a) := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,mul_comm]
  have hi (s : A → Bool) (_ : s ∈ univ) :=
    (linear_moment M (fun a : Fiber s true => t a.val)).1.mul_const (paired (restricted c s false))
  unfold shifted piece
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi,paired_add hs hc]
  apply sum_congr rfl
  intro s _
  rw [integral_mul_const,(linear_moment M (fun a : Fiber s true => t a.val)).2]


end Chaos

end Subthree.Frob.Residual.Retain
