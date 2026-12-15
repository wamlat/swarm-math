import Subthree.PointConditional

/-! The squared errors in the window approximation tend to zero on every fibre with the representation. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {f g : Space → ℝ}
open Loeb
variable {Λ : Measure Space}
open ProbabilityTheory
variable {ρ : Measure Ξ} {K : Kernel Ξ Ω} [IsMarkovKernel K]
  {Y : Ω → ℝ} {b : Bool → Space → ℝ} {Z : Bool → Ω → ℝ}

theorem Represents.sqError_zero {x : Ξ} (hr : Represents D (K x) Y f)
    (hp : D.Law (K x)) (C : Cover) :
    Tendsto (fun n => D.sqError K n C f Y x) atTop (𝓝 0) := by
  have ht := ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp (hr.window_limit hp C)
  have ht' := ht.pow 2
  rw [ENNReal.toReal_zero,zero_pow (by decide : 2 ≠ 0)] at ht'
  apply ht'.congr
  intro n
  rw [Paths.sqError,second_toLp ((hr.window_lp hp C n).sub hr.residual),Lp.norm_toLp]
  rfl

lemma Paths.sqError_nn (D : Paths Ω) (K : Kernel Ξ Ω) (n : ℕ) (C : Cover)
    (f : Space → ℝ) (Y : Ω → ℝ) (x : Ξ) :
    0 ≤ D.sqError K n C f Y x := integral_nonneg fun _ => sq_nonneg _

lemma Paths.sqError_add (D : Paths Ω) (K : Kernel Ξ Ω) (n : ℕ) (C : Cover)
    (b : Bool → Space → ℝ) (Z : Bool → Ω → ℝ) (x : Ξ) (j : Bool) :
    D.sqError K n C (b j) (Z j) x ≤ D.sqError K n C (b true) (Z true) x +
      D.sqError K n C (b false) (Z false) x := by
  cases j
  · exact le_add_of_nonneg_left (D.sqError_nn ..)
  exact le_add_of_nonneg_right (D.sqError_nn ..)

end Subthree.Frob.Prefix
