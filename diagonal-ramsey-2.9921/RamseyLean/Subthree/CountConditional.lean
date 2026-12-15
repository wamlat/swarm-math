import Subthree.CountForecast

/-! For each actual forecast the conditional mean equals the integral of its coordinate against the mark intensity. -/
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

omit [StandardBorelSpace Ω] [Nonempty Ω] in
lemma Series.observed (hn : Tendsto n U atTop) (h : Captures (D.source hn) Y H)
    (a : D.Index) :
    Observed μ Y (Lists.paired ((D.term a).left.matchKernel (D.term a).right))
      (fun ω => readout (H ω) (D.code a)) := by
  have he := h.observed hn (D.code a)
  rw [D.source_code hn] at he
  exact he

lemma CountTerm.conditional (T : CountTerm μ n) (hn : Tendsto n U atTop)
    (hm : Monotone p) (hy : AEMeasurable Y (pairLaw μ))
    {f : Ω → ℝ} {g : Types p → ℝ} (hg : Measurable g)
    (hc : Converges (draws μ) (Lists.paired (T.left.forecastKernel T.right T.part T.part))
      (fun x => g (Loeb.project p x)))
    (ho : Observed μ Y (Lists.paired (T.left.matchKernel T.right)) f) :
    ∀ᵐ z ∂typesLaw μ p, Integrable f (kernel μ p Y z) ∧
      (∫ ω, f ω ∂kernel μ p Y z) = g z := by
  have ht : T.left.μ = μ := T.data.law true
  have he := Lists.forecast_mean (R := T.left) (S := T.right) (p := p) (Y := Y) (f := f) (g := g)
    hn (T.good true) (T.good false) T.same hm
  rw [ht] at he
  exact he hy hg hc ho.meas ho.conv

end Subthree.Frob.Prefix
