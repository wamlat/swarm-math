import Subthree.GaussianCost

/-! An orthogonal matrix preserves the product standard Gaussian law and the simultaneous shift pairing. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace Normal
open Subthree.Regular.Rescale Subthree.Regular.Frame
open _root_.Matrix Frob Frob.Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] [DecidableEq I] {Q : Matrix I I ℝ}

def turn (Q : Matrix I I ℝ) (x : I → ℝ) (i : I) := (Q * Tensor.vec x) i ()

omit [DecidableEq I] in
lemma turn_meas (Q : Matrix I I ℝ) : Measurable (turn Q) := by
  refine Measurable.of_eval fun i => ?_
  simp only [turn,Matrix.mul_apply,Tensor.vec,Matrix.of_apply]
  fun_prop

omit [DecidableEq I] in
lemma turn_pair (Q : Matrix I I ℝ) (s x : I → ℝ) :
    (∑ i, s i * turn Q x i) = ∑ i, turn Qᵀ s i * x i := by
  have he := move_left Q (Tensor.vec x) (Tensor.vec s)
  rw [real_inner_comm,real_inner_comm (Qᵀ * _),entries,entries] at he
  exact he

lemma turn_square (h : Orth Q) (x : I → ℝ) :
    (∑ i, turn Q x i ^ 2) = ∑ i, x i ^ 2 := by
  have he := congrArg (·^2) (h.norm_left (Tensor.vec x))
  rw [squares,squares] at he
  exact he

lemma turn_slide (h : Orth Q) (s x : I → ℝ) :
    slide (turn Q s) (turn Q x) = slide s x := by
  have he := move_left Q (Tensor.vec s) (Q * Tensor.vec x)
  rw [h.cancel,entries,entries] at he
  unfold slide
  rw [turn_square h]
  exact congrArg (fun t => exp (t - (∑ i, (s i)^2)/2)) he

lemma turn_gaussian (h : Orth Q) :
    Subthree.Regular.GaussianCoordinates (stdLaw I) (fun i x => turn Q x i) := by
  refine ⟨fun i => (measurable_pi_apply i).comp (turn_meas Q),?_⟩
  intro a
  have he := (standard_coordinates I).laplace (turn Qᵀ a)
  simp only [turn_square h.transpose] at he
  simp_rw [turn_pair]
  exact he

theorem turn_law (h : Orth Q) : (stdLaw I).map (turn Q) = stdLaw I := by
  have ht := turn_gaussian h
  have he := ht.independent.map_fun_eq_pi_map (fun i => (ht.meas i).aemeasurable)
  simp only [ht.margin] at he
  exact he

end Normal
end Subthree.Ent
