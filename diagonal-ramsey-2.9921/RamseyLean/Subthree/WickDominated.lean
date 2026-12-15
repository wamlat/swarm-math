import Subthree.WickSeries

/-! Uniform control of the exponential series on the compact interval of variances. -/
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

lemma partialExp_bound (s : ℕ) (z : ℝ) :
    ‖partialExp z s‖ ≤ Real.exp |z| := by
  apply (norm_sum_le _ _).trans
  simpa only [norm_div,norm_pow,Real.norm_eq_abs,Nat.abs_cast] using
    (Real.sum_le_exp_of_nonneg (abs_nonneg z) s)

lemma partialExp_limit (z : ℝ) : Tendsto (partialExp z) atTop (𝓝 (Real.exp z)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp z).tendsto_sum_nat

variable {β : ProbabilityMeasure (Interval M)}

theorem Mixing.trunc_limit (hb : Mixing μ x β) (t : ℝ) :
    Tendsto (trunc (gramLimit μ x) t) atTop
      (𝓝 ((∫ a, Real.exp (-t^2/2*a.val) ∂(β : Measure (Interval M)) : ℝ) : ℂ)) := by
  have he : Tendsto (fun s => ∫ a, partialExp (-t^2/2*a.val) s ∂(β : Measure (Interval M)))
      atTop (𝓝 (∫ a, Real.exp (-t^2/2*a.val) ∂(β : Measure (Interval M)))) := by
    refine tendsto_integral_of_dominated_convergence (fun a => Real.exp |(-t^2/2)*a.val|)
      (fun n => ?_) ?_ (fun n => .of_forall fun a => partialExp_bound _ _)
        (.of_forall fun a => partialExp_limit _)
    · unfold partialExp
      exact Continuous.aestronglyMeasurable (by fun_prop)
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _)
  exact (Complex.continuous_ofReal.continuousAt.tendsto.comp he).congr
    fun s => (hb.trunc_integral t s).symm


end Wick

end Subthree.Frob
