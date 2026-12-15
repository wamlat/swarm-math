import Subthree.GroupStableMeans

/-! The conditional means of the individual test counts converge on almost every fibre. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Cells MeasureTheory
variable {S : Lists W L n}
variable [∀ i, DecidableEq (L i)]
  {P : ∀ i, L i → Finset (L i) → Prop} {r i : ℕ} {w : Loeb.Pair W i}
variable {B : Fin d → ∀ i, L i → Finset (L i) → Prop}
open Loeb Tensor.Rooted
variable [∀ i, Nonempty (W i)]
  {p : ℕ → Level W} {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  {Y : Loeb.Point (Loeb.Pair W) → Ω} {a b : Ω → ℝ} {F : ℕ → Ω → ℝ}

theorem local_mean_limit (hu : R.Binary) (hv : S.Binary) (h : S.μ = R.μ)
    (hn : Tendsto n U atTop) (p : ℕ → Level W) (hy : AEMeasurable Y (pairLaw R.μ))
    (ha : Observed R.μ Y (R.localCount S P) a)
    (ht : ∀ r, Observed R.μ Y (R.stageCount S r P) (F r))
    (hb : Observed R.μ Y (paired (R.matchKernel S)) b) :
    ∀ᵐ z ∂typesLaw R.μ p, Tendsto (fun r => ∫ ω, F r ω ∂kernel R.μ p Y z) atTop
      (𝓝 (∫ ω, a ω ∂kernel R.μ p Y z)) := by
  refine ha.mean_limit ht hb (count_square R S h) p hy (fun r => stage_range hu hv r P) ?_
  filter_upwards [stages_exact hu hv h hn] with x hx
  filter_upwards [hx] with r hr
  exact hr.mono fun _ hi => hi P

theorem selection_mean_limit (hu : R.Binary) (hv : S.Binary) (h : S.μ = R.μ)
    (hn : Tendsto n U atTop) (p : ℕ → Level W) (hy : AEMeasurable Y (pairLaw R.μ))
    (ha : Observed R.μ Y (R.localSelections S B) a)
    (ht : ∀ r, Observed R.μ Y (R.stageSelections S r B) (F r))
    (hb : Observed R.μ Y (paired (R.matchKernel S)) b) :
    ∀ᵐ z ∂typesLaw R.μ p, Tendsto (fun r => ∫ ω, F r ω ∂kernel R.μ p Y z) atTop
      (𝓝 (∫ ω, a ω ∂kernel R.μ p Y z)) := by
  refine ha.mean_limit ht (hb.pow d) (count_powers R S h d) p hy
    (fun r => stage_selection_range hu hv r B) ?_
  filter_upwards [exact_zones R S h hn] with x hx
  filter_upwards [hx] with r hr
  exact hr.mono fun _ hi => picks_exact hu hv hi.1 hi.2 B

end Subthree.Frob.Lists
