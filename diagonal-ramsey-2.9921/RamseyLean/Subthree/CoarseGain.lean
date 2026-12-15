import Subthree.CoarseSquares

/-! At finite size the change in a conditional tensor mean has squared norm equal to the gain in its mean square. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
namespace Split
variable (D : Split μ A) (H : Split μ V) (x : W → Vec K)
  {g : V → A}

def barycenter (a : A) := meanVec (D.part a) x
def energy := D.law.mean fun a => ‖D.barycenter x a‖^2

omit [Fintype K] in
lemma law_test (f : A → ℝ) :
    μ.mean (fun w => f (D.tag w)) = D.law.mean f := by
  simpa only [Weights.mean_const] using D.total (fun a _ => f a)

lemma dot_test (f : A → Vec K) :
    μ.mean (fun w => ⟪f (D.tag w),x w⟫) = D.law.mean (fun a => ⟪f a,D.barycenter x a⟫) := by
  simp only [barycenter,mean_test]
  exact D.total (fun a w => ⟪f a,x w⟫)

theorem gain (hg : ∀ w, g (H.tag w) = D.tag w) :
    H.law.mean (fun a => ‖D.barycenter x (g a) - H.barycenter x a‖^2) =
      H.energy x - D.energy x := by
  have he := H.dot_test x (fun a => D.barycenter x (g a))
  have hf := H.law_test (fun a => ‖D.barycenter x (g a)‖^2)
  simp only [hg,D.dot_test,real_inner_self_eq_norm_sq] at he hf
  rw [D.law_test (fun a => ‖D.barycenter x a‖^2)] at hf
  simp only [norm_sub_sq_real,Weights.mean_sub,Weights.mean_add,Weights.mean_scale,← he,← hf,
    energy]
  ring

end Split

end Subthree.Frob.Residual.Retain
