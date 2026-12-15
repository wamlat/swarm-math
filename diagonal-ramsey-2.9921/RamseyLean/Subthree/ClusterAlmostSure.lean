import Subthree.ClusterLimit

/-! Almost every pair of rows eventually has the exact groups at all sufficiently fine stages. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Cells MeasureTheory
variable {S : Lists W L n}

variable [∀ i, Nonempty (W i)] [∀ i, DecidableEq (L i)]

theorem clustered (R S : Lists W L n) (h : S.μ = R.μ) (hn : Tendsto n U atTop) :
    ∀ᵐ x ∂Loeb.pairLaw R.μ, ∀ᶠ r in atTop, ∀ᶠ i in U,
      Clustered (R.larger S i) (n i) r (R.found S i (x.val i)) := by
  rw [ae_iff]
  have ht := ENNReal.tendsto_ofReal (failure_zero R S h hn)
  rw [ENNReal.ofReal_zero] at ht
  apply nonpos_iff_eq_zero.mp
  apply ge_of_tendsto ht
  refine Eventually.of_forall fun r => ?_
  rw [← Loeb.law_lift]
  apply measure_mono
  intro x hx
  rw [Loeb.mem]
  apply Ultrafilter.eventually_not.mpr
  intro hg
  apply hx
  filter_upwards [eventually_ge_atTop r] with s hs
  exact hg.mono fun _ hi => hi.mono hs

theorem exact_zones (R S : Lists W L n) (h : S.μ = R.μ) (hn : Tendsto n U atTop) :
    ∀ᵐ x ∂Loeb.pairLaw R.μ, ∀ᶠ r in atTop, ∀ᶠ i in U,
      pairLevel (n i) ≤ Labels.radius r ∧
      Clustered (R.larger S i) (n i) r (R.found S i (x.val i)) := by
  filter_upwards [clustered R S h hn] with x hx
  filter_upwards [hx] with r hr
  exact ((pairLevel_zero.comp hn).eventually (ge_mem_nhds (radius_pos r))).and hr

end Subthree.Frob.Lists
