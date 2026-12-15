import Subthree.WickDominated

/-! The normal scale mixture is the image of a product probability law. -/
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

def scale (w : Interval M × ℝ) := √w.1.val * w.2

def normalMix (β : ProbabilityMeasure (Interval M)) : ProbabilityMeasure ℝ :=
  ⟨((β : Measure (Interval M)).prod (gaussianReal 0 1)).map scale,inferInstance⟩

lemma scale_integral (a : Interval M) (t : ℝ) :
    (∫ y, Complex.exp ((t:ℂ) * (scale (a,y) : ℂ) * Complex.I) ∂gaussianReal 0 1) =
      (Real.exp (-t^2/2*a.val) : ℂ) := by
  calc
    _ = charFun (gaussianReal 0 1) (t*√a.val) := by
      rw [charFun_apply_real]
      apply integral_congr_ae
      filter_upwards with y
      simp [scale,mul_assoc]
    _ = _ := by
      rw [charFun_gaussianReal,Complex.ofReal_exp]
      congr 1
      rw [← Complex.ofReal_pow,mul_pow,Real.sq_sqrt a.property.1]
      push_cast
      ring

lemma normalMix_char (β : ProbabilityMeasure (Interval M)) (t : ℝ) :
    charFun (normalMix β : Measure ℝ) t =
      ((∫ a, Real.exp (-t^2/2*a.val) ∂(β : Measure (Interval M)) : ℝ) : ℂ) := by
  rw [charFun_apply_real,← integral_complex_ofReal]
  let ν := (β : Measure (Interval M)).prod (gaussianReal 0 1)
  change (∫ y, Complex.exp ((t:ℂ) * (y:ℂ) * Complex.I) ∂ν.map scale) = _
  have hc : Continuous (scale (M := M)) := by unfold scale; fun_prop
  rw [integral_map hc.aemeasurable (by fun_prop)]
  unfold ν
  rw [integral_prod]
  · exact integral_congr_ae (.of_forall fun a => scale_integral a t)
  apply Integrable.of_bound (by fun_prop) 1
  filter_upwards with w
  rw [← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]


end Wick

end Subthree.Frob
