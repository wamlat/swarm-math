import Subthree.WickCompact
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Bound derivatives of the characteristic function by even moments. -/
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

omit [DecidableEq A] in
lemma empirical_lp (ν : Weights A) (f : A → ℝ) (q : ℝ≥0∞) :
    MemLp id q (empirical ν f : Measure ℝ) := by
  change MemLp id q (∑ i, ENNReal.ofReal (ν.mass i) • Measure.dirac (f i))
  suffices ∀ s : Finset A, MemLp id q (∑ i ∈ s,
      ENNReal.ofReal (ν.mass i) • Measure.dirac (f i)) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact ((memLp_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure ih

variable {ν : Measure ℝ} [IsFiniteMeasure ν]

lemma derivative_bound {n : ℕ} (hn : Even n) (hv : MemLp id n ν) (t : ℝ) :
    ‖iteratedDeriv n (charFun ν) t‖ ≤ ∫ x, x^n ∂ν := by
  rw [iteratedDeriv_charFun hv,norm_mul,norm_pow,Complex.norm_I,one_pow,one_mul]
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  filter_upwards with x
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,hn.pow_abs,
    ← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I,mul_one]

lemma taylor_bound {n : ℕ} (hn : Even (n+1)) (hv : ∀ k : ℕ, MemLp id k ν)
    (t : ℝ) (ht : 0 < t) :
    ‖charFun ν t - taylorWithinEval (charFun ν) n Set.univ 0 t‖ ≤
      (∫ x, x^(n+1) ∂ν) * t^(n+1) / n.factorial := by
  have ed (k : ℕ) (a : ℝ) (ha : a ∈ Set.Icc 0 t) :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc ht)
      ((contDiff_charFun (hv k)).contDiffAt (x := a)) ha
  have hx : t ∈ Set.Icc 0 t := ⟨ht.le,le_rfl⟩
  have hf : ContDiffOn ℝ ((n:WithTop ℕ∞)+1) (charFun ν) (Set.Icc 0 t) := by
    simpa using (contDiff_charFun (hv (n+1))).contDiffOn (s := Set.Icc 0 t)
  have he := taylor_mean_remainder_bound ht.le hf hx (fun y hy =>
    (congrArg norm (ed (n+1) y hy)).le.trans (derivative_bound hn (hv _) y))
  simp only [sub_zero] at he
  rw [taylor_within_apply] at he ⊢
  simpa only [ed _ 0 ⟨le_rfl,ht.le⟩,iteratedDerivWithin_univ] using he


end Wick

end Subthree.Frob
