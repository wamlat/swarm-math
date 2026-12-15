import Subthree.WickFactorial

/-! The limiting error vanishes by comparison with an exponential series. -/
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

lemma Mixing.bound (hb : Mixing μ x β) (k : ℕ) :
    gramLimit μ x (2*k) ∈ Set.Icc 0 ((coeff k:ℝ) * (M^2)^k) := by
  rw [hb.even]
  constructor
  · exact mul_nonneg (Nat.cast_nonneg _)
      (integral_nonneg fun a => pow_nonneg a.property.1 _)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply le_trans (b := ∫ _ : Interval M, (M^2)^k ∂(β : Measure (Interval M)))
  · exact integral_mono_of_nonneg (.of_forall fun a => pow_nonneg a.property.1 _)
      (integrable_const _) (.of_forall fun a =>
        pow_le_pow_left₀ a.property.1 a.property.2 _)
  simp

lemma Mixing.error_limit (hb : Mixing μ x β) (t : ℝ) :
    Tendsto (errorBound (gramLimit μ x) t) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have he := (Real.summable_pow_div_factorial (M^2*t^2/2)).tendsto_atTop_zero.const_mul (M^2*t^2)
  rw [mul_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he ?_ ?_
  · intro k
    exact div_nonneg (mul_nonneg (hb.bound (k+1)).1 (Even.pow_nonneg (even_two_mul _) _))
      (Nat.cast_nonneg _)
  intro k
  dsimp only
  rw [← error_identity]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (hb.bound (k+1)).2 (Even.pow_nonneg (even_two_mul _) _)) (Nat.cast_nonneg _)


end Wick

end Subthree.Frob
