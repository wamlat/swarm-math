import Subthree.PathFinite

/-! All conditional counting measures arise from the same measurable system of paths. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}
variable [∀ i, Nonempty (W i)]
  {Ω : Type} [MeasurableSpace Ω] {Y : Point (Pair W) → Ω} {H : Ω → History}
open Tensor.Rooted
variable [StandardBorelSpace Ω] [Nonempty Ω] {p : ℕ → Level W}
  [∀ i, DecidableEq (W i)]

variable {D : Paths Ω}

theorem Captures.law (h : Captures B Y D.data) (hn : Tendsto n U atTop)
    (hp : Ready B p) (hm : Monotone p) (hy : AEMeasurable Y (pairLaw μ)) :
    ∀ᵐ x ∂typesLaw μ p, D.Law (kernel μ p Y x) := by
  filter_upwards [h.finite p hy,h.factorials hn hp hm hy] with x hx hf
  exact ⟨hx,hf⟩

end Subthree.Frob.Prefix
