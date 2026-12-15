import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Integer Laplace transforms determine the law on the nonnegative
half line. Push forward by exp(-x) and approximate on [0,1]. -/
noncomputable section
namespace Subthree.Regular
open MeasureTheory Real Set Filter
open scoped Topology

namespace Laplace
open Polynomial

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

lemma finite (h : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f μ := by
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hf.norm.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable _ (h.mono fun _ ht => hx ht)

lemma approx (h : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) {f g : ℝ → ℝ} {ε : ℝ}
    (hf : Continuous f) (hg : Continuous g) (hb : ∀ x ∈ Icc (0:ℝ) 1, |f x - g x| < ε) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ ε := by
  rw [← integral_sub (finite h hf) (finite h hg),← Real.norm_eq_abs]
  have hl : ∀ᵐ x ∂μ, ‖f x - g x‖ ≤ ε :=
    h.mono (fun x hx => by rw [Real.norm_eq_abs]; exact (hb _ hx).le)
  simpa using norm_integral_le_of_norm_le_const hl

theorem cube (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) (hν : ∀ᵐ x ∂ν, x ∈ Icc (0:ℝ) 1)
    (mom : ∀ n : ℕ, (∫ x, x^n ∂μ) = ∫ x, x^n ∂ν) : μ = ν := by
  have hp (p : ℝ[X]) : (∫ x, p.eval x ∂μ) = ∫ x, p.eval x ∂ν := by
    induction p using Polynomial.induction_on' with
    | add p q ih jh =>
      simp_rw [eval_add]
      rw [integral_add (finite hμ p.continuous) (finite hμ q.continuous),
        integral_add (finite hν p.continuous) (finite hν q.continuous),ih,jh]
    | monomial n a =>
      simp_rw [eval_monomial]
      rw [integral_const_mul,integral_const_mul,mom]
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have hc : Continuous (fun x => f x) := f.continuous
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨p,hp'⟩ := exists_polynomial_near_of_continuousOn 0 1 _ hc.continuousOn (ε/2)
    (half_pos hε)
  have h₁ := abs_sub_le_iff.mp (approx hμ p.continuous hc hp')
  have h₂ := abs_sub_le_iff.mp (approx hν p.continuous hc hp')
  rw [hp p] at h₁
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

def down (x : ℝ) := exp (-x)

omit [IsProbabilityMeasure μ] in
lemma range (h : ∀ᵐ x ∂μ, 0 ≤ x) : ∀ᵐ x ∂μ.map down, x ∈ Icc (0:ℝ) 1 := by
  apply (ae_map_iff (p := fun x => x ∈ Icc (0:ℝ) 1) (f := down) (μ := μ)
    (by unfold down; fun_prop) measurableSet_Icc).2
  exact h.mono fun x hx => ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr hx)⟩

theorem unique (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hν : ∀ᵐ x ∂ν, 0 ≤ x)
    (lap : ∀ n : ℕ, (∫ x, exp (-(n:ℝ)*x) ∂μ) = ∫ x, exp (-(n:ℝ)*x) ∂ν) :
    μ = ν := by
  have hm : Measurable down := by unfold down; fun_prop
  have : IsProbabilityMeasure (μ.map down) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (ν.map down) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have he : μ.map down = ν.map down := by
    apply cube (range hμ) (range hν)
    intro n
    rw [integral_map hm.aemeasurable (by fun_prop),integral_map hm.aemeasurable (by fun_prop)]
    simpa only [down,← exp_nat_mul,mul_neg,neg_mul] using lap n
  have hg : Measurable (fun x => -log x) := by fun_prop
  have hi : (fun x => -log x) ∘ down = id := by ext; simp [down]
  simpa only [Measure.map_map hg hm,hi,Measure.map_id] using
    congrArg (Measure.map (fun x => -log x)) he

end Laplace
end Subthree.Regular
