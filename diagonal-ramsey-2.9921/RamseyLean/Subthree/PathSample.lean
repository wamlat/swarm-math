import Subthree.PathData

/-! The everywhere consistent history retains the exact graph observations on the common sample. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}
variable [∀ i, Nonempty (W i)]
  {Ω : Type} [MeasurableSpace Ω] {Y : Point (Pair W) → Ω} {H : Ω → History}

lemma Captures.clean (h : Captures B Y H) :
    Captures B Y (Prefix.clean h.meas).data := by
  intro r
  refine ⟨(measurable_pi_apply r).comp (Prefix.clean h.meas).meas,?_⟩
  filter_upwards [h.consistent,(h r).exact_value] with x hx hr
  rw [clean_same h.meas hx]
  exact hr

lemma Captures.lift {Ξ : Type} [MeasurableSpace Ξ] {V : Point (Pair W) → Ξ}
    {f : Ξ → Ω} (h : Captures B Y H) (hf : Measurable f)
    (he : ∀ᵐ x ∂pairLaw μ, f (V x) = Y x) :
    Captures B V (H ∘ f) := by
  intro r
  refine ⟨(h r).meas.comp hf,?_⟩
  filter_upwards [(h r).exact_value,he] with x hx hy
  simpa only [Function.comp_apply,hy] using hx

theorem captures_joint {f : Ω → History} (hf : Measurable f)
    (he : ∀ᵐ x ∂pairLaw μ, f (Y x) = history B x) :
    Captures B Y (clean hf).data := by
  have h : Captures B Y f := (history_exact B).lift hf he
  exact h.clean

end Subthree.Frob.Prefix
