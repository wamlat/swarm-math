import Subthree.CountErrors

/-! The same signed function of the mark represents the residual on almost every conditional space. -/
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

def Series.jump (D : Series μ n) (j : Bool) := finalValue (fun m => D.value m j)

omit [∀ i, Nonempty (W i)] in
lemma Series.jump_meas (D : Series μ n) (j : Bool) : Measurable (D.jump j) :=
  finalValue_meas (fun m => D.value_meas m j)

theorem Series.Seen.represents (hs : D.Seen p) (hn : Tendsto n U atTop)
    (h : Captures (D.source hn) Y V.data) (hp : Ready (D.source hn) p)
    (hm : Monotone p) (hy : AEMeasurable Y (pairLaw μ)) {j : Bool}
    (ha : D.Approx j K) (ho : Observed μ Y K f)
    (hf : ∀ᵐ z ∂typesLaw μ p, MemLp f 2 (kernel μ p Y z)) :
    ∀ᵐ z ∂typesLaw μ p, Represents V (kernel μ p Y z) f (D.jump j) ∧
      ∀ᵐ y ∂V.intensity (kernel μ p Y z),
        Tendsto (fun m => D.value m j y) atTop (𝓝 (D.jump j y)) := by
  obtain ⟨q⟩ := hs.forecasts
  filter_upwards [h.law hn hp hm hy,h.moments hn p hy,q.errors hn h hm hy ha ho,hf]
    with z hz hu he hl
  have ht (m : ℕ) := D.support hu m j
  exact hz.representation (a := fun m => D.depth m j) (u := fun m => D.value m j) ht hl
    (fast_of_second (fun m => (hz.compensate_iso (ht m)).1) hl he)

end Subthree.Frob.Prefix
