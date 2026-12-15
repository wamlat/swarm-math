import Subthree.Variance

/-! The regular test at 1/(n+2) suffices. A quadratic upper bound
on the fee is needed only near zero. -/
noncomputable section
namespace Subthree.Marginal
open Ramsey Real MeasureTheory Filter Finset Poisson
open scoped ENNReal Topology
variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {μ : Measure Ω} {X : Ω → ℝ} {a : Model Ω M} {j : Bool} {K t : ℝ}


def rate (n : ℕ) : Ratio :=
  ⟨1/((n:ℚ)+1+1),by positivity, (div_lt_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg (α := ℚ) n)])⟩

lemma pos (n : ℕ) : 0 < ((rate n).val : ℝ) := by
  simp only [rate,Rat.cast_div,Rat.cast_add,Rat.cast_one,Rat.cast_natCast]
  positivity

lemma zero : Tendsto (fun n => ((rate n).val : ℝ)) atTop (𝓝 0) := by
  simpa only [rate,Function.comp_def,Rat.cast_div,Rat.cast_add,Rat.cast_one,Rat.cast_natCast,
    Nat.cast_add,Nat.cast_one] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)

def Centre (a : Model Ω M) (μ : Measure Ω) : Prop :=
  ∀ j, Integrable (a.regular j) μ ∧ (∫ w, a.regular j w ∂μ) = 0

def Prices (a : Model Ω M) (μ : Measure Ω) : Prop :=
  ∀ j (r : Ratio), a.Ordinary μ (.single j r.val)

def Quadratic (a : Model Ω M) (j : Bool) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ r : Ratio, (r.val:ℝ) ≤ ε →
    a.μ j*a.K j r.val ≤ K*(r.val:ℝ)^2

def Second (a : Model Ω M) (μ : Measure Ω) (j : Bool) (K : ℝ) :=
  Integrable (fun w => (a.regular j w)^2) μ ∧ (∫ w, (a.regular j w)^2 ∂μ) ≤ 2*K

lemma Prices.mgf (h : Prices a μ) (j : Bool) (r : Ratio) :
    Bound μ (fun w => exp ((r.val:ℝ)*a.regular j w)) (exp (a.μ j*a.K j r.val)) := by
  simpa only [Bound,Model.Ordinary,Model.score,Model.cost,Mode.eval,payoff,
    Mode.which,true_or,↓reduceIte] using h j r

lemma Prices.finite (h : Prices a μ) (j : Bool) (r : Ratio) :
    Integrable (fun w => exp ((r.val:ℝ)*a.regular j w)) μ :=
  (real_bound (f := fun w => exp ((r.val:ℝ)*a.regular j w))
    (measurable_const.mul (a.regMeas _)).exp (fun _ => (exp_pos _).le)
    (exp_pos _).le (h.mgf j r)).1

theorem Prices.second [IsProbabilityMeasure μ] (h : Prices a μ)
    (hc : Centre a μ) (hk : Quadratic a j K) : Second a μ j K := by
  obtain ⟨hK,ε,hε,hq⟩ := hk
  apply variance (a.regMeas j) (hc j).1 (hc j).2 hK zero pos
  filter_upwards [zero.eventually (gt_mem_nhds hε)] with n hn
  exact (h.mgf j (rate n)).mono (fun _ => le_rfl) (exp_le_exp.mpr (hq _ (le_of_lt hn)))

theorem Prices.inactive [IsProbabilityMeasure μ] (h : Prices a μ)
    (hc : Centre a μ) (hi : a.μ j = 0) : ∀ᵐ w ∂μ, a.regular j w = 0 := by
  have hq : Quadratic a j 0 := ⟨le_rfl,1,one_pos,fun _ _ => by simp [hi]⟩
  obtain ⟨h₁,h₂⟩ := h.second hc hq
  rw [mul_zero] at h₂
  have hn : 0 ≤ (fun w => (a.regular j w)^2) := fun _ => sq_nonneg _
  have hh := (integral_eq_zero_iff_of_nonneg hn h₁).mp (h₂.antisymm (integral_nonneg hn))
  exact hh.mono fun w hw => sq_eq_zero_iff.mp hw

end Subthree.Marginal
