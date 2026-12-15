import Subthree.WordValue

/-! The factorial rectangle identity. The limiting forecast is fixed before the choice of either event. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Cells MeasureTheory
variable {S : Lists W L n} {G : ∀ i, L i → L i → Prop}
  {μ : ∀ i, Weights (W i)} {F : Loeb.Point (Loeb.Pair W) → ℝ}
variable [∀ i, Nonempty (W i)] [∀ i, DecidableEq (W i)] [∀ i, DecidableEq (L i)]
  {P Q : Partition W n}

theorem Relation.rectangle (hg : Relation R S G) (hn : Tendsto n U atTop)
    (hp : R.Suitable P) (hq : S.Suitable Q)
    (h : S.μ = R.μ) (hf : Loeb.Converges (Loeb.draws R.μ) (paired (R.forecastKernel S P Q)) F)
    (E A : Event W) (d : ℕ) :
    Tendsto (fun i => (Loeb.draws R.μ i).mean (Loeb.masked (Loeb.box E A)
      (paired (R.restricted S G d)) i)) U
      (𝓝 (∫ x in Loeb.lift (Loeb.box E A), F x ^ d ∂Loeb.pairLaw R.μ)) := by
  obtain ⟨Z,hz⟩ := observe_event R E
  obtain ⟨Y,hy⟩ := observe_event S A
  have ht := hg.compare hn Z Y d (mark_abs E) (mark_abs A) hz hy
  rw [h] at ht
  have hl := ht.add (forecast_power hn hp hq h hf Z Y E A d)
  simpa only [sub_add_cancel,zero_add,corr_box] using hl

theorem Relation.on_rectangle (hg : Relation R S G) (hn : Tendsto n U atTop)
    (hp : R.Suitable P) (hq : S.Suitable Q)
    (h : S.μ = R.μ) (hf : Loeb.Converges (Loeb.draws R.μ) (paired (R.forecastKernel S P Q)) F)
    {J : Loeb.Point (Loeb.Pair W) → ℝ}
    (hj : Loeb.Converges (Loeb.draws R.μ) (paired (R.restricted S G d)) J)
    (E A : Event W) :
    (∫ x in Loeb.lift (Loeb.box E A), J x ∂Loeb.pairLaw R.μ) =
      ∫ x in Loeb.lift (Loeb.box E A), F x ^ d ∂Loeb.pairLaw R.μ :=
  tendsto_nhds_unique (hj.on_event (restricted_square R S h G d) (Loeb.box E A))
    (hg.rectangle hn hp hq h hf E A d)

end Subthree.Frob.Lists
