import Subthree.LoebNormalRec

/-! The scalar recurrence evaluates the characteristic function Taylor polynomials and the error terms. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {v : ℝ}

lemma NormalRec.trunc (h : NormalRec ρ v) (t : ℝ) (s : ℕ) :
    Wick.trunc (Wick.raw ρ) t s = (Wick.partialExp (-t^2/2*v) s : ℂ) := by
  induction s with
  | zero => simp [Wick.trunc,Wick.partialExp]
  | succ s ih =>
    unfold Wick.trunc Wick.partialExp at ih ⊢
    rw [show 2*(s+1) = 2*s+1+1 by omega,sum_range_succ,sum_range_succ _ (2*s),
      h.odd,Complex.ofReal_zero,mul_zero,add_zero,ih,sum_range_succ _ s,Complex.ofReal_add,
      h.even,Complex.ofReal_mul,Complex.ofReal_natCast,Wick.scalar_identity,mul_pow]
    congr 2
    ring

lemma NormalRec.error (h : NormalRec ρ v) (t : ℝ) :
    Tendsto (Wick.errorBound (Wick.raw ρ) t) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have he := (Real.summable_pow_div_factorial (v*t^2/2)).tendsto_atTop_zero.const_mul (v*t^2)
  rw [mul_zero] at he
  apply he.congr
  intro k
  rw [Wick.errorBound,h.even,Wick.error_identity]

end Subthree.Frob.Loeb
