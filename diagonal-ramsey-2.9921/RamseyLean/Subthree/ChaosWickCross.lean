import Subthree.ChaosWickVector

/-! The second moment of two Wick entries is the sum over pairings across the two factors. -/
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
theorem wick_cross (M : Matrix K I ℝ) {P : Matrix K K ℝ} (hp : M*Mᵀ = P)
    (t : A → K) (u : B → K) :
    Integrable (fun w => wickVector A P (M * Tensor.vec w) t () *
      wickVector B P (M * Tensor.vec w) u ()) (Frame.stdLaw I) ∧
    (∫ w, wickVector A P (M * Tensor.vec w) t () *
      wickVector B P (M * Tensor.vec w) u () ∂Frame.stdLaw I) = paired (across P t u) := by
  have hs (i j : K) : -P i j = -P j i := by
    rw [← hp]
    simp only [Matrix.mul_apply,Matrix.transpose_apply,mul_comm]
  have ht (a b : A) := hs (t a) (t b)
  have hu (a b : B) := hs (u a) (u b)
  have h := shifted_moment M (Sum.elim t u) (disjoint_symm ht hu)
  rw [hp,across_cancel] at h
  have he (x : Vec K) :
      (fun a => x (Sum.elim t u a) ()) =
      Sum.elim (fun a => x (t a) ()) (fun b => x (u b) ()) := by
    funext a
    cases a <;> rfl
  simp only [he,shifted_disjoint ht hu] at h
  exact h


end Chaos

end Subthree.Frob.Residual.Retain
