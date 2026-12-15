import Subthree.GroupFibre

/-! Pass from eventual equality on the common graph sample to convergence of conditional integrals. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor Tensor.Rooted
variable {p : ℕ → Level W} {n m : ℕ}
open ProbabilityTheory
variable [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] {μ : ∀ i, Weights (W i)}
  {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  {Y : Point (Pair W) → Ω} {f : Ω → ℝ} {g : Types p → ℝ}

theorem stable_integral (p : ℕ → Level W) (hy : AEMeasurable Y (pairLaw μ))
    {F : ℕ → Ω → ℝ} (hF : ∀ r, Measurable (F r)) (hf : Measurable f)
    {b : Ω → ℝ} (hb : Measurable b) (hi : Integrable (fun x => b (Y x)) (pairLaw μ))
    (hm : ∀ r, ∀ᵐ x ∂pairLaw μ, |F r (Y x)| ≤ b (Y x))
    (he : ∀ᵐ x ∂pairLaw μ, ∀ᶠ r in atTop, F r (Y x) = f (Y x)) :
    ∀ᵐ z ∂typesLaw μ p, Tendsto (fun r => ∫ ω, F r ω ∂kernel μ p Y z) atTop
      (𝓝 (∫ ω, f ω ∂kernel μ p Y z)) := by
  have ht (r) : ∀ᵐ z ∂typesLaw μ p, ∀ᵐ ω ∂kernel μ p Y z, |F r ω| ≤ b ω :=
    on_fibres p hy (P := fun ω => |F r ω| ≤ b ω)
      (measurableSet_le (continuous_abs.measurable.comp (hF r)) hb) (hm r)
  filter_upwards [stable_on_fibres p hy hF hf he,ae_all_iff.mpr ht,
    (conditional_int p hy hb hi).2] with z hz ha hc
  apply tendsto_integral_of_dominated_convergence b (fun r => (hF r).aestronglyMeasurable) hc
  · simpa only [Real.norm_eq_abs] using ha
  exact hz.mono fun _ hh => tendsto_const_nhds.congr' (hh.mono fun _ e => e.symm)

end Subthree.Frob.Loeb
