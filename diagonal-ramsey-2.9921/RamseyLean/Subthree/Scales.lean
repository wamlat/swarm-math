import Subthree.SingleTests
import Subthree.Tangent

/-! A proposed regular marginal is specified by its real Laplace
transform and second moment. Identifying the limit as a member of
this class is an extraction obligation. The bound on its scales
follows from the single tests on that same law. -/
noncomputable section
namespace Subthree.Marginal
open Ramsey Real MeasureTheory Filter Finset Poisson
open scoped ENNReal Topology
variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {μ : Measure Ω} {X : Ω → ℝ} {a : Model Ω M} {j : Bool} {K t : ℝ}

open Compare

def marginal (a : Model Ω M) (μ : Measure Ω) (j : Bool) := μ.map (a.regular j)
def V (ν : Measure ℝ) := ∫ x, x^2 ∂ν
def atom (c t : ℝ) := (-log (1-c*t)-c*t)/2

structure Spectrum (ν : Measure ℝ) where
  g : ℝ
  c : ℕ → ℝ
  hg : 0 ≤ g
  hc : ∀ n, 0 ≤ c n
  int : Integrable (fun x => x) ν
  zero : (∫ x, x ∂ν) = 0
  sq : Integrable (fun x => x^2) ν
  total : HasSum (fun n => (c n)^2/2) (V ν-g)
  transform : ∀ t : ℝ, t < 1 → (∀ n, c n*t < 1) →
    ∃ z : ℝ, HasSum (fun n => atom (c n) t) z ∧
      (∫⁻ x, ENNReal.ofReal (exp (t*x)) ∂ν) = ENNReal.ofReal (exp (g*t^2/2+z))
  pole : ∀ t : ℝ, 0 < t → t < 1 → ∀ n, 1 < c n*t →
    (∫⁻ x, ENNReal.ofReal (exp (t*x)) ∂ν) = ∞

def Laws (a : Model Ω M) (μ : Measure Ω) := ∀ j, Spectrum (marginal a μ j)

lemma Spectrum.individual {ν : Measure ℝ} (d : Spectrum ν) (n : ℕ) :
    (d.c n)^2/2 ≤ V ν := by
  have h := d.total.summable.le_tsum n (fun i _ => by positivity)
  rw [d.total.tsum_eq] at h
  exact h.trans (sub_le_self _ d.hg)

lemma Laws.centre (d : Laws a μ) : Centre a μ := by
  intro j
  have hi := (d j).int
  have he := (d j).zero
  unfold marginal at hi he
  rw [integrable_map_measure measurable_id'.aestronglyMeasurable (a.regMeas _).aemeasurable] at hi
  rw [integral_map (a.regMeas _).aemeasurable measurable_id'.aestronglyMeasurable] at he
  exact ⟨hi,he⟩

lemma V_nonneg (ν : Measure ℝ) : 0 ≤ V ν :=
  integral_nonneg (fun x => sq_nonneg x)

lemma Laws.bound [IsProbabilityMeasure μ] (d : Laws a μ)
    (h : Prices a μ) (hk : Quadratic a j K) :
    V (marginal a μ j) ≤ 2*K := by
  unfold V marginal
  rw [integral_map (a.regMeas _).aemeasurable
    (show Measurable (fun x : ℝ => x^2) by fun_prop).aestronglyMeasurable]
  exact (h.second d.centre hk).2

lemma Laws.unit (d : Laws a μ) (h : Prices a μ) (j : Bool) (n : ℕ) :
    (d j).c n ≤ 1 := by
  by_contra! bad
  have hc := zero_lt_one.trans bad
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn ((div_lt_one hc).mpr bad)
  have hp := (one_div_pos.mpr hc).trans hr
  let s : Ratio := ⟨r, by exact_mod_cast hp.le, by exact_mod_cast hr'⟩
  have hx := (d j).pole r hp hr' n (by rw [mul_comm]; exact (div_lt_iff₀ hc).mp hr)
  unfold marginal at hx
  rw [lintegral_map (show Measurable (fun x : ℝ => ENNReal.ofReal (exp ((r:ℝ)*x))) by
    fun_prop) (a.regMeas j)] at hx
  exact (lt_of_le_of_lt (h.mgf j s) ENNReal.ofReal_lt_top).ne hx

lemma marginal_prob [IsProbabilityMeasure μ] (a : Model Ω M) (j : Bool) :
    IsProbabilityMeasure (marginal a μ j) := mapped (a.regMeas _)

lemma product_law (a : Model Ω M) (μ : Measure Ω) :
    independent (μ.map (pair a)) = (marginal a μ true).prod (marginal a μ false) := by
  unfold independent
  rw [Measure.map_map measurable_fst (pair_meas _),Measure.map_map measurable_snd (pair_meas _)]
  rfl

lemma Laws.inactive [IsProbabilityMeasure μ] (d : Laws a μ) (h : Prices a μ)
    (hz : a.μ false = 0) : marginal a μ false = Measure.dirac 0 := by
  unfold marginal
  have he : a.regular false =ᵐ[μ] fun _ => (0:ℝ) := h.inactive d.centre hz
  rw [Measure.map_congr he,Measure.map_const,measure_univ,one_smul]

end Subthree.Marginal
