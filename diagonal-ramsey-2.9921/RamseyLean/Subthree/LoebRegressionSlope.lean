import Subthree.LoebNormalIndependent

/-! The regression slope gives an orthogonal residual, also when the first variable is constant zero. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory Compare
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  {f g : ℝ → ℝ≥0∞} {X Y : Ω → ℝ} {d : ℝ}

lemma slope_zero (hx : MemLp X 2 ν) (h : (∫ ω, X ω ^ 2 ∂ν) = 0) (Y : Ω → ℝ) :
    (∫ ω, X ω * Y ω ∂ν) = 0 := by
  have hz := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hx.integrable_sq).mp h
  apply integral_eq_zero_of_ae
  filter_upwards [hz] with ω hω
  have he : X ω ^ 2 = 0 := hω
  rw [sq_eq_zero_iff.mp he,zero_mul]
  rfl

lemma slope_orthogonal (hx : MemLp X 2 ν) (hy : MemLp Y 2 ν) (h : 0 ≤ ∫ ω, X ω * Y ω ∂ν) :
    ∃ d : ℝ, 0 ≤ d ∧ (∫ ω, X ω * (Y ω - d * X ω) ∂ν) = 0 := by
  let v := ∫ ω, X ω ^ 2 ∂ν
  let c := ∫ ω, X ω * Y ω ∂ν
  let d := c / v
  refine ⟨d,div_nonneg h (integral_nonneg fun _ => sq_nonneg _),?_⟩
  have he (ω) : X ω * (Y ω - d * X ω) = X ω * Y ω - d * X ω ^ 2 := by ring
  have ht : Integrable (fun ω => X ω * Y ω) ν := hx.integrable_mul hy
  simp_rw [he]
  rw [integral_sub ht (hx.integrable_sq.const_mul _),integral_const_mul]
  change c - c/v * v = 0
  by_cases hv : v = 0
  · rw [hv,mul_zero,sub_zero]
    exact slope_zero hx hv Y
  rw [div_mul_cancel₀ _ hv,sub_self]

end Subthree.Frob.Loeb
