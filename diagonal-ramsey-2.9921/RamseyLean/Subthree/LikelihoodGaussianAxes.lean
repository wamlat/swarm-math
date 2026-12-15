import Subthree.LikelihoodDiagonalUpper

/-! Restriction to any collection of distinct Gaussian coordinates preserves the standard law. Rotation diagonalizes the centered form. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}
open MeasureTheory ProbabilityTheory Regular Regular.Frame
open Ent (HasMean)
open Ent.Normal (turn turn_law turn_meas stretch slide surplus gain)
variable {I J K Ω : Type} [Fintype I] [Fintype J] [Fintype K] [MeasurableSpace Ω]
  {μ : Measure Ω} {x r d : ℝ} {a : I → ℝ}
variable {f₁ f₂ : Ω → ℝ} {M N : ℝ}
variable {v : I → ℝ} {b : Vec I} {T : Matrix I I ℝ}

lemma coordinates_law {e : I → J} (he : Function.Injective e) :
    (stdLaw J).map (fun w i => w (e i)) = stdLaw I := by
  have h := standard_coordinates J
  have ht := (h.independent.precomp he).map_fun_eq_pi_map
    (fun i => (measurable_pi_apply (e i)).aemeasurable)
  simpa only [h.margin] using! ht

variable [DecidableEq I]

def centerForm (T : Matrix I I ℝ) (w : I → ℝ) :=
  ⟪Tensor.vec w,T * Tensor.vec w⟫ - T.trace

lemma center_axes (q : Axes I) (a w : I → ℝ) :
    centerForm (q.mat a) w = centeredSquares a (Ent.Normal.turn q.Qᵀ w) := by
  have h : ⟪Tensor.vec w,q.mat a * Tensor.vec w⟫ =
      ∑ i, a i * (Ent.Normal.turn q.Qᵀ w i)^2 := by
    rw [Axes.mat,Matrix.mul_assoc,Matrix.mul_assoc,real_inner_comm,move_left,entries]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.diagonal_mul,pow_two,mul_assoc]
    rfl
  rw [centerForm,h,q.trace,← sum_sub_distrib,centeredSquares]
  simp only [mul_sub,mul_one]

lemma center_exp (hL : 0 ≤ L) (ht : Tᵀ = T) (h : ‖T‖ ≤ L) :
    Upper (stdLaw I) (fun w => exp (rate L * |centerForm T w|)) (2*envelope L) := by
  obtain ⟨q,a,rfl⟩ := axes T ht
  have he := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [q.norm_sq] at he
  simp only [center_axes]
  exact (diagonal_exp hL he).via (turn_meas _) (turn_law q.ortho.transpose)

end Chaos

end Subthree.Frob.Residual.Retain
