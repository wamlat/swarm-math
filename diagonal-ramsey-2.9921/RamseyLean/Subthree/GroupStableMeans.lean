import Subthree.GroupReading

/-! A common dominating graph observable and eventual equality at finite levels suffice for convergence on almost every fibre. -/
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

variable {K H : ∀ i, Pair W i → ℝ} {a b : Ω → ℝ}
  {T : ℕ → ∀ i, Pair W i → ℝ} {F : ℕ → Ω → ℝ}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
lemma Observed.stable (ha : Observed μ Y K a) (ht : ∀ r, Observed μ Y (T r) (F r))
    (he : ∀ᵐ x ∂pairLaw μ, ∀ᶠ r in atTop, ∀ᶠ i in U, T r i (x.val i) = K i (x.val i)) :
    ∀ᵐ x ∂pairLaw μ, ∀ᶠ r in atTop, F r (Y x) = a (Y x) := by
  filter_upwards [ha.conv,ae_all_iff.mpr fun r => (ht r).conv,he] with x hx hy hz
  filter_upwards [hz] with r hr
  exact tendsto_nhds_unique ((hy r).congr' hr) hx

theorem Observed.mean_limit (ha : Observed μ Y K a) (ht : ∀ r, Observed μ Y (T r) (F r))
    (hb : Observed μ Y H b) (hs : Square (draws μ) H)
    (p : ℕ → Level W) (hy : AEMeasurable Y (pairLaw μ))
    (hm : ∀ r i w, 0 ≤ T r i w ∧ T r i w ≤ H i w)
    (he : ∀ᵐ x ∂pairLaw μ, ∀ᶠ r in atTop, ∀ᶠ i in U, T r i (x.val i) = K i (x.val i)) :
    ∀ᵐ z ∂typesLaw μ p, Tendsto (fun r => ∫ ω, F r ω ∂kernel μ p Y z) atTop
      (𝓝 (∫ ω, a ω ∂kernel μ p Y z)) :=
  stable_integral p hy (fun r => (ht r).meas) ha.meas hb.meas
    (hb.conv.integrable hs.first.choose_spec) (fun r => (ht r).bound hb (hm r))
    (ha.stable ht he)

end Subthree.Frob.Loeb
