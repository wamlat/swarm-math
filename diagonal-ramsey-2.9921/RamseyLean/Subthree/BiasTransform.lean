import Subthree.BiasMoments

/-! The exponential tilt turns the mixed moment identity into a recurrence for the normalized count moments. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N Z X Y : Ω → ℝ}
  {r n m : ℕ} {v t u : ℝ}
variable {C : ℕ → ℕ → ℝ}

def moments (ν : Measure Ω) (N Z : Ω → ℝ) (r n : ℕ) :=
  ∫ ω, N ω ^ r * Z ω ^ n ∂ν

def transform (ν : Measure Ω) (N Z : Ω → ℝ) (r : ℕ) (t : ℝ) :=
  ∫ ω, N ω ^ r * exp (t * Z ω) ∂ν

lemma tilted_eq (ν : Measure Ω) (N Z : Ω → ℝ) (v : ℝ) (r : ℕ) (t : ℝ) :
    tilted ν N Z v r t = transform ν N Z r t / exp (v*t^2/2) := by
  simp only [tilted,weight,← mul_div_assoc,integral_div,transform]

lemma PairLaw.generates (h : PairLaw ν N Z v) (r : ℕ) (t : ℝ) :
    Generates (moments ν N Z r) t (transform ν N Z r t) :=
  h.regular.weighted_sum (h.count.lp r) t

theorem PairLaw.recursion (h : PairLaw ν N Z v) (hm : Mixed (moments ν N Z) C) :
    Recursion (tilted ν N Z v) (fun i => multiplier (C i)) where
  base := h.base
  coefficients _ := mult_quad _
  step r t := by
    simp only [tilted_eq,hm.sum (F := transform ν N Z) (fun j => h.generates j t) r,
      sum_div,mul_div_assoc]

end Subthree.Frob.Loeb.Bias
