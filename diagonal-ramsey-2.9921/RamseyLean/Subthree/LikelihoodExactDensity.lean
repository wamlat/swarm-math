import Subthree.LikelihoodFactorFormula

/-! The exact Gaussian likelihood is positive with mass one, and its entropy is precisely the price of the profile. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}
open MeasureTheory ProbabilityTheory Regular Regular.Frame
variable {ε δ b c M r : ℝ} {p₁ p₂ e e' h : ScalarTest}
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {v : Vec J} {T : Matrix I I ℝ}
  {φ : ℝ → ℝ}
open Quad (vectorize flatten)
open Ent.Normal (pair_inner)
variable {P : Matrix I I ℝ} {S : Vec (I × I)}
open Ent.Normal (positive_pair axes_pair axes_positive)
variable {d : ℝ} (X : Sample)
open Ent (HasMean)
variable {k : ℕ}
variable {l : Filter Sample} {Y : Matrix I I ℝ}
variable {p' : ℕ} {a : ℝ}
open Ent.Normal (turn turn_meas turn_pair turn_square)
open scoped ENNReal
open Ent.Normal (slide stretch slide_meas stretch_meas rent gain surplus fee)
open Regular.Rescale (weight weight_pos)
open Ent (Cost)
variable {σ x : ℝ}

def Sample.spread (t : ℝ) (i : X.I) := √(1-t*X.a i)

def Sample.density (t : ℝ) := X.factor t (X.spread t)

lemma Sample.range_mul (hx : X.inUnit) (ht : 0 ≤ t) (hu : t < 1) (i : X.I) :
    t*X.a i < 1 := (mul_le_of_le_one_right ht (hx i).2).trans_lt hu

lemma Sample.spread_pos (hx : X.inUnit) (ht : 0 ≤ t) (hu : t < 1) (i : X.I) :
    0 < X.spread t i := sqrt_pos.mpr (sub_pos.mpr (X.range_mul hx ht hu i))

lemma Sample.density_pos (hx : X.inUnit) (ht : 0 ≤ t) (hu : t < 1) (w : X.Ω) :
    0 < X.density t w := X.factor_pos _ (X.spread_pos hx ht hu) _

lemma Sample.density_meas (t : ℝ) : Measurable (X.density t) := X.factor_meas _ _

lemma spread_fee (hx : x < 1) : fee (√(1-x)) = Regular.f x / 2 := by
  have he := (sub_pos.mpr hx).le
  rw [fee,Real.sq_sqrt he,Real.log_sqrt he,Regular.f]
  ring

theorem Sample.density_cost (hx : X.inUnit) (ht : 0 ≤ t) (hu : t < 1) :
    Cost X.law (X.density t) 1 (X.price t) := by
  have hh := X.factor_cost t (X.spread_pos hx ht hu)
  have he (i : X.I) : fee (X.spread t i) = Regular.f (t*X.a i)/2 :=
    spread_fee (X.range_mul hx ht hu i)
  simp only [he,← Finset.sum_div,← add_div] at hh
  exact hh

end Chaos

end Subthree.Frob.Residual.Retain
