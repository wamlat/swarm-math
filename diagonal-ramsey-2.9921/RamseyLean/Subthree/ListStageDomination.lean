import Subthree.ListStageTests

/-! All powers of the common dominating count are integrable on almost every fibre, and each mark count stabilizes there. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Tensor Tensor.Rooted
open scoped RealInnerProductSpace Matrix.Norms.Frobenius
variable {μ : ∀ i, Weights (W i)} {S : Lists W L n} {K J : Type}
open Cells MeasureTheory Loeb
variable [∀ i, DecidableEq (L i)] {p : ℕ → Level W}
  {I : ℕ → Type} [∀ i, Fintype (I i)]
  {X Z : Side R.μ I J}
  {P : K → ∀ i, L i → Finset (L i) → Prop}
variable [∀ i, Nonempty (W i)] {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [Nonempty Ω] {Y : Point (Pair W) → Ω} {H : J → Ω → ℝ}
  {T : ℕ → K → Ω → ℝ} {D : K → Ω → ℕ} {b : Ω → ℝ}
variable [Countable K] [Countable J]

omit [∀ i, DecidableEq (L i)] in
lemma count_majorant (h : S.μ = R.μ) (p : ℕ → Level W)
    (hy : AEMeasurable Y (pairLaw R.μ)) (hb : Observed R.μ Y (paired (R.matchKernel S)) b) :
    ∀ᵐ u ∂typesLaw R.μ p, Bias.Powers (Loeb.kernel R.μ p Y u) b := by
  have hi := ae_all_iff.mpr fun k => (hb.pow k).integrable (count_powers R S h k) p hy
  exact hi.mono fun _ hu => ⟨hb.meas,hu⟩

theorem stage_dominated (hu : R.Binary) (hv : S.Binary) (h : S.μ = R.μ)
    (hn : Tendsto n U atTop) (p : ℕ → Level W) (hy : AEMeasurable Y (pairLaw R.μ))
    (hb : Observed R.μ Y (paired (R.matchKernel S)) b)
    (hc : ∀ r k, Observed R.μ Y (R.stageCount S r (P k)) (T r k))
    (hd : ∀ k, Observed R.μ Y (R.localCount S (P k)) (fun ω => (D k ω:ℝ))) :
    ∀ᵐ u ∂typesLaw R.μ p, Bias.Dominated (Loeb.kernel R.μ p Y u) T
      (fun k ω => (D k ω:ℝ)) := by
  have he := ae_all_iff.mpr fun k => stable_on_fibres p hy
    (fun r => (hc r k).meas) (hd k).meas ((hd k).stable (fun r => hc r k) (by
      filter_upwards [stages_exact hu hv h hn] with x hx
      filter_upwards [hx] with r hr
      exact hr.mono fun _ hi => hi (P k)))
  have hm := ae_all_iff.mpr fun k => ae_all_iff.mpr fun r => on_fibres p hy
    (P := fun ω => |T r k ω| ≤ b ω)
    (measurableSet_le (continuous_abs.measurable.comp (hc r k).meas) hb.meas)
    ((hc r k).bound hb (stage_range hu hv r (P k)))
  filter_upwards [count_majorant h p hy hb,hm,he] with u h1 h2 h3
  exact Bias.Dominated.stable (fun r k => (hc r k).meas) (fun k => (hd k).meas) h1 h2 h3

end Subthree.Frob.Lists
