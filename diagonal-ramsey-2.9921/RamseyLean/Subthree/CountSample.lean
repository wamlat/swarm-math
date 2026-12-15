import Subthree.CountCombination

/-! Both the mark readouts and all forecasts are measurable on the common pair of type and outcome spaces. -/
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

def Series.Forecasts.estimate (q : D.Forecasts p) (V : Paths Ω) (m : ℕ) (j : Bool)
    (z : Types p × Ω) :=
  D.combo m j (V.data z.2) (fun a => q.g a z.1)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
lemma Series.Forecasts.meas_estimate (q : D.Forecasts p) (V : Paths Ω) (m : ℕ) (j : Bool) :
    Measurable (q.estimate V m j) := by
  apply Finset.measurable_sum
  intro a _
  let i := D.loc m j a
  have hm : Measurable (fun ω => readout (V.data ω) i) :=
    (measurable_of_countable (fun T : Snapshot i => (T.total (Fin.last i):ℝ))).comp
      ((measurable_pi_apply i).comp V.meas)
  exact measurable_const.mul ((hm.comp measurable_snd).sub ((q.meas _).comp measurable_fst))

theorem Series.Forecasts.estimate_eq (q : D.Forecasts p) (hn : Tendsto n U atTop)
    (h : Captures (D.source hn) Y V.data) (hm : Monotone p)
    (hy : AEMeasurable Y (pairLaw μ)) :
    ∀ᵐ z ∂typesLaw μ p, ∀ m j ω,
      V.compensate (kernel μ p Y z) (D.depth m j) (D.value m j) ω =
        q.estimate V m j (z,ω) := by
  filter_upwards [h.moments hn p hy,q.mean hn h hm hy] with z hz hg
  exact D.compensation hz hg

end Subthree.Frob.Prefix
