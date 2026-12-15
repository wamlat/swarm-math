import Subthree.PathMeans

/-! All positive integer moments of each count are integrable under almost every joint conditional law. -/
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

variable {D : Paths Ω}

theorem Captures.powers (h : Captures B Y H) (hn : Tendsto n U atTop)
    (p : ℕ → Level W) (hy : AEMeasurable Y (pairLaw μ)) :
    ∀ᵐ x ∂typesLaw μ p, ∀ r d : ℕ,
      Integrable (fun ω => readout (H ω) r ^ d) (kernel μ p Y x) := by
  apply ae_all_iff.mpr
  intro r
  apply ae_all_iff.mpr
  intro d
  have ht := Lists.count_powers ((B r).rows true) ((B r).rows false)
    (((B r).law false).trans ((B r).law true).symm) d
  rw [(B r).law] at ht
  exact ((h.observed hn r).pow d).integrable ht p hy

theorem Captures.moments (h : Captures B Y D.data) (hn : Tendsto n U atTop)
    (p : ℕ → Level W) (hy : AEMeasurable Y (pairLaw μ)) :
    ∀ᵐ x ∂typesLaw μ p, ∀ r, Integrable (coord r) (D.intensity (kernel μ p Y x)) ∧
      Integrable (fun y => coord r y ^ 2) (D.intensity (kernel μ p Y x)) := by
  filter_upwards [h.powers hn p hy] with x hx
  intro r
  exact ⟨(D.read_mean _ r (by simpa only [pow_one] using hx r 1)).1,
    (D.read_square _ r (hx r 2)).1⟩

end Subthree.Frob.Prefix
