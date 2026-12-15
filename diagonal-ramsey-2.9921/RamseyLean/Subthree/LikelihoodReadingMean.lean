import Subthree.RunTypicalSpectrum

/-! The mean of each centered square is zero, also after rotation and projection to the left coordinates. -/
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

lemma centered_mean (a : I → ℝ) : HasMean (stdLaw I) (centeredSquares a) 0 := by
  have hi (i : I) : HasMean (stdLaw I) (fun w => a i * ((w i)^2-1)) 0 := by
    have hh := HasMean.via (measurable_pi_apply i)
      ((standard_coordinates I).margin i) Ent.Normal.square
    have he := hh.add (HasMean.const (stdLaw I) (-1))
    simpa only [add_neg_cancel,mul_zero,sub_eq_add_neg] using! he.scale (a i)
  simpa only [sum_const_zero] using! HasMean.total hi

lemma center_mean [DecidableEq I] (q : Axes I) (a : I → ℝ) :
    HasMean (stdLaw I) (centerForm (q.mat a)) 0 := by
  have hh := (centered_mean a).via (turn_meas _) (turn_law q.ortho.transpose)
  exact hh.congr (fun w => (center_axes q a w).symm) rfl

lemma quadratic_mean [DecidableEq I] (v : Vec J) (q : Axes I) (a : I → ℝ) (n : ℕ) :
    HasMean (stdLaw (I ⊕ J)) (fun w => reading v (q.mat a) w (n+1)) 0 := by
  simp only [reading,← q.poly_power]
  exact HasMean.via (by fun_prop)
    (coordinates_law (e := (Sum.inl : I → I ⊕ J)) Sum.inl_injective) (center_mean _ _)

end Chaos

end Subthree.Frob.Residual.Retain
