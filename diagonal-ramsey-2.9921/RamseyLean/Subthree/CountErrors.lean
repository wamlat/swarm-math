import Subthree.CountRate

/-! The graph error estimate passes to the difference between the compensated approximation and the observed score. -/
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
variable {D : Series μ n} {V : Paths Ω}
variable {K : ∀ i, Pair W i → ℝ} {f : Ω → ℝ}

def Series.Approx (D : Series μ n) (j : Bool) (K : ∀ i, Pair W i → ℝ) :=
  ∀ m, ∀ᶠ i in U, (draws μ i).mean (fun w =>
    ((D.batch m j).raw i w.1 w.2 - K i w)^2) ≤ speed m ^ 3

theorem Series.Forecasts.errors (q : D.Forecasts p) (hn : Tendsto n U atTop)
    (h : Captures (D.source hn) Y V.data) (hm : Monotone p)
    (hy : AEMeasurable Y (pairLaw μ)) {j : Bool} (ha : D.Approx j K)
    (ho : Observed μ Y K f) :
    ∀ᵐ z ∂typesLaw μ p, ∀ᶠ m in atTop, second (kernel μ p Y z)
      (V.compensate (kernel μ p Y z) (D.depth m j) (D.value m j) - f) < speed m ^ 2 := by
  let G (m) (z : Types p × Ω) := q.estimate V m j z - f z.2
  let L (m i : ℕ) (w : Pair W i) := (D.batch m j).raw i w.1 w.2 - K i w
  have he m : Measurable (G m) :=
    (q.meas_estimate V m j).sub (ho.meas.comp measurable_snd)
  have hl m : Converges (draws μ) (L m) (fun x => G m (Loeb.project p x,Y x)) := by
    filter_upwards [q.converges hn h m j,ho.conv] with x hx hx'
    exact hx.sub hx'
  filter_upwards [q.estimate_eq hn h hm hy,fast_fibre (p := p) (K := L) (G := G) hy he hl ha]
    with z hz ht
  filter_upwards [ht] with m hmt
  simp only [second,Pi.sub_apply,hz]
  exact hmt

end Subthree.Frob.Prefix
