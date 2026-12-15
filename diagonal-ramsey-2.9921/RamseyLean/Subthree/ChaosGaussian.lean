import Subthree.ChaosShifted

/-! Isserlis' formula in scalar form for any list of coordinates of a linear image of independent standard normals. -/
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

omit [Fintype K] [DecidableEq K] in
lemma gaussian_entry (P : Matrix K K ℝ) (t : A → K) :
    Wick.gaussian A (pairTensor P) t () = paired (fun a b => P (t a) (t b)) := by
  simp only [Wick.gaussian,paired,Matrix.sum_apply,weight,Tensor.copies,pairTensor,
    Tensor.vec,Matrix.of_apply]

omit [DecidableEq K] in
lemma linear_moment (M : Matrix K I ℝ) (t : A → K) :
    Integrable (fun w => ∏ a, (M * Tensor.vec w) (t a) ()) (Frame.stdLaw I) ∧
      (∫ w, ∏ a, (M * Tensor.vec w) (t a) () ∂Frame.stdLaw I) =
        paired (fun a b => (M*Mᵀ) (t a) (t b)) := by
  let Z := Tensor.vec (fun r : A → K => if r = t then 1 else 0)
  have he (y : Vec (A → K)) : ⟪y,Z⟫ = y t () := by
    simp [entries,Z,Tensor.vec]
  have hx := transformed_word M Z
  simp only [he,word_const,gaussian_entry] at hx
  exact hx


end Chaos

end Subthree.Frob.Residual.Retain
