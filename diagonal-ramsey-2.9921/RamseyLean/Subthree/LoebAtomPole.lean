import Subthree.LoebAtomDecomposition

/-! The first atom forces unbounded exponential moments when the parameter approaches its pole from below. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {X : Ω → ℝ} {a b t x V : ℝ} {c : ℕ → ℝ}

lemma near_pole (ha : 0 < a) (ht : 1 < a*t) {M : ℝ} (hm : 0 ≤ M) :
    ∃ s : ℝ, 0 < s ∧ s < t ∧ a*s < 1 ∧ M < Marginal.atom a s := by
  let r := -(2*M+2)
  have hr : r < 0 := by unfold r; linarith
  let s := (1-exp r)/a
  have hs : a*s = 1-exp r := mul_div_cancel₀ _ ha.ne'
  have hl : a*s < 1 := hs.trans_lt (sub_lt_self _ (exp_pos r))
  refine ⟨s,div_pos (sub_pos.mpr (exp_lt_one_iff.mpr hr)) ha,
    lt_of_mul_lt_mul_left (hl.trans ht) ha.le,hl,?_⟩
  rw [Marginal.atom,hs,sub_sub_cancel,Real.log_exp]
  unfold r
  linarith [exp_pos (-(2*M+2))]

def extendedMgf (μ : Measure ℝ) (t : ℝ) :=
  ∫⁻ x, ENNReal.ofReal (exp (t*x)) ∂μ

lemma smaller_mgf {μ : Measure ℝ} [IsProbabilityMeasure μ] (ha : 0 ≤ a) (ht : a ≤ t) :
    extendedMgf μ a ≤ 1 + extendedMgf μ t := by
  have he : (∫⁻ _ : ℝ, (1:ℝ≥0∞) ∂μ) = 1 := by simp
  unfold extendedMgf
  rw [← he,← lintegral_add_left measurable_const]
  apply lintegral_mono
  intro x
  rcases le_total x 0 with hx | hx
  · have hh := exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha hx)
    exact (ENNReal.ofReal_le_one.mpr hh).trans (le_add_right le_rfl)
  exact le_add_left (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht hx)))

end Subthree.Frob.Loeb
