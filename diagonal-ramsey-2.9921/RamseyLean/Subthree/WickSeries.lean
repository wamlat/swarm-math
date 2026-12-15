import Subthree.WickError

/-! Each limiting Taylor polynomial is an average of exponential polynomials. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Wick
variable {A B D J : Type}
variable {I W : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (W i)]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]
  [Fintype J] [DecidableEq J]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {h : HasMoments μ x}
  {v z : Seq (Slots Bool I)} {M c : ℝ}
open Cells

open MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {p : ℕ → Level W} {Y : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y]

variable {β : ProbabilityMeasure (Interval M)}

def partialExp (z : ℝ) (s : ℕ) := ∑ k ∈ range s, z^k / k.factorial

lemma Mixing.series (hb : Mixing μ x β) (t : ℝ) (s : ℕ) :
    trunc (gramLimit μ x) t s =
      ((∑ k ∈ range s, (-t^2/2)^k / k.factorial *
        ∫ a, a.val^k ∂(β : Measure (Interval M)) : ℝ) : ℂ) := by
  induction s with
  | zero => simp [trunc]
  | succ s ih =>
    unfold trunc at ih ⊢
    rw [show 2*(s+1) = 2*s+1+1 by omega,sum_range_succ,sum_range_succ _ (2*s),
      hb.odd _ (odd_two_mul_add_one s),Complex.ofReal_zero,mul_zero,add_zero,ih,
      sum_range_succ _ s,Complex.ofReal_add,hb.even,Complex.ofReal_mul,Complex.ofReal_natCast]
    rw [scalar_identity]

lemma Mixing.trunc_integral (hb : Mixing μ x β) (t : ℝ) (s : ℕ) :
    trunc (gramLimit μ x) t s =
      ((∫ a, partialExp (-t^2/2*a.val) s ∂(β : Measure (Interval M)) : ℝ) : ℂ) := by
  rw [hb.series]
  unfold partialExp
  rw [integral_finsetSum]
  · congr 1
    apply sum_congr rfl
    intro k _
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with a
    rw [mul_pow]
    ring
  exact fun k _ => Continuous.integrable_of_hasCompactSupport (by fun_prop)
    (HasCompactSupport.of_compactSpace _)


end Wick

end Subthree.Frob
