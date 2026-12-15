import Subthree.CountConditional

/-! One collection of predictions works simultaneously for all terms on the conditional spaces. -/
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

structure Series.Forecasts (D : Series μ n) (p : ℕ → Level W) where
  g : D.Index → Types p → ℝ
  meas : ∀ a, Measurable (g a)
  pred : ∀ a, Converges (draws μ) (Lists.paired ((D.term a).left.forecastKernel
    (D.term a).right (D.term a).part (D.term a).part)) (fun x => g a (Loeb.project p x))

lemma Series.Seen.forecasts (h : D.Seen p) : Nonempty (D.Forecasts p) := by
  choose g hm hp using fun a => h a
  exact ⟨⟨g,hm,hp⟩⟩

theorem Series.Forecasts.mean (q : D.Forecasts p) (hn : Tendsto n U atTop)
    (h : Captures (D.source hn) Y V.data) (hm : Monotone p)
    (hy : AEMeasurable Y (pairLaw μ)) :
    ∀ᵐ z ∂typesLaw μ p, ∀ a : D.Index,
      (∫ y, coord (D.code a) y ∂V.intensity (kernel μ p Y z)) = q.g a z := by
  apply ae_all_iff.mpr
  intro a
  filter_upwards [(D.term a).conditional hn hm hy (q.meas a) (q.pred a)
    (Series.observed hn h a)] with z hz
  exact (V.read_mean _ _ hz.1).2.trans hz.2

end Subthree.Frob.Prefix
