import Subthree.GraphWickGrowth
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! The probability law of a function of two independent draws from a finite distribution. -/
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

def squared (ν : Weights A) : Weights (A × A) where
  mass s := ν.mass s.1 * ν.mass s.2
  nonneg s := mul_nonneg (ν.nonneg _) (ν.nonneg _)
  total := by simp only [Fintype.sum_prod_type,← mul_sum,ν.total,mul_one]

omit [DecidableEq A] in
lemma squared_mean (ν : Weights A) (f : A → A → ℝ) :
    (squared ν).mean (fun s => f s.1 s.2) = ν.avg f := by
  simp only [Weights.mean,squared,Weights.avg,Fintype.sum_prod_type]

def empirical (ν : Weights A) (f : A → Y) : ProbabilityMeasure Y :=
  ⟨∑ i, ENNReal.ofReal (ν.mass i) • Measure.dirac (f i),⟨by
    simp only [Measure.finsetSum_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => ν.nonneg i),ν.total,ENNReal.ofReal_one]⟩⟩

omit [DecidableEq A] in
lemma empirical_integral (ν : Weights A) (f : A → Y) (g : Y → ℝ) :
    (∫ y, g y ∂(empirical ν f : Measure Y)) = ν.mean (fun i => g (f i)) := by
  change (∫ y, g y ∂(∑ i, ENNReal.ofReal (ν.mass i) • Measure.dirac (f i))) = _
  rw [integral_finsetSum_measure]
  · simp only [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (ν.nonneg _),
      smul_eq_mul,Weights.mean]
  intro i _
  exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

def pairsLaw (ν : Weights A) (f : A → A → Y) := empirical (squared ν) fun s => f s.1 s.2

omit [DecidableEq A] in
lemma pairs_integral (ν : Weights A) (f : A → A → Y) (g : Y → ℝ) :
    (∫ y, g y ∂(pairsLaw ν f : Measure Y)) = ν.avg (fun i j => g (f i j)) := by
  rw [pairsLaw,empirical_integral]
  exact squared_mean ν (fun i j => g (f i j))


end Wick

end Subthree.Frob
