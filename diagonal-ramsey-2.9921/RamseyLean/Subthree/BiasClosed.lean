import Subthree.BiasMomentLimit

/-! The rooted expansion and every required cumulant identity are preserved by convergence of moments. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N Z X Y : Ω → ℝ}
  {r n m : ℕ} {v t u : ℝ}
variable {C : ℕ → ℕ → ℝ}
variable {A B J K : Type} [Fintype A] [Fintype B]
open Tensor.Rooted
variable {H : J → Ω → ℝ} [DecidableEq A]
variable {σ : J → Bool} {c : Bool → B → ℝ} {j : B → J}
variable {Ω' : Type} [MeasurableSpace Ω'] {μ : Measure Ω'}
  {F : ℕ → J → Ω' → ℝ}

theorem MomentLimit.law (h : MomentLimit μ F ν H) (hf : ∀ i, MomentLaw μ (F i)) :
    MomentLaw ν H where
  integrable := h.integrable
  expand s a := by
    have hs := h.tendsto s
    simp_rw [fun i => (hf i).expand s a] at hs
    exact tendsto_nhds_unique hs (tendsto_finsetSum _ fun p _ =>
      (h.cum (subword s p)).mul (h.tendsto (remainder s p)))

theorem MomentLimit.thin (h : MomentLimit μ F ν H) (hf : ∀ i, Thin μ (F i) σ) :
    Thin ν H σ where
  toMomentLaw := h.law fun i => (hf i).toMomentLaw
  higher s hs := by
    have ht := h.cum s
    simp only [fun i => (hf i).higher s hs] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds

omit [DecidableEq A] in
lemma mono_meas (hm : ∀ j, Measurable (H j)) (s : A → J) : Measurable (monomial H s) :=
  Finset.measurable_prod _ fun _ _ => hm _

theorem MomentLimit.map {pr : Ω' → Ω} (h : MomentLimit μ F μ (fun j => H j ∘ pr))
    (hp : Measurable pr) (hh : ∀ j, Measurable (H j)) : MomentLimit μ F (μ.map pr) H where
  integrable s := (integrable_map_measure (mono_meas hh s).aestronglyMeasurable
    hp.aemeasurable).mpr (h.integrable s)
  tendsto s := by
    rw [rawMoment,integral_map hp.aemeasurable (mono_meas hh s).aestronglyMeasurable]
    exact h.tendsto s

end Subthree.Frob.Loeb.Bias
