import Subthree.WordMasked

/-! The value of a fixed suitable forecast represents every other suitable prediction, also after adding arbitrary row events. -/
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

theorem forecast_transfer (hn : Tendsto n U atTop) (hp : R.Suitable P) (hq : S.Suitable Q)
    (h : S.μ = R.μ) (hf : Loeb.Converges (Loeb.draws R.μ) (paired (R.forecastKernel S P Q)) F)
    {P' Q' : Partition W n} (hp' : R.Suitable P') (hq' : S.Suitable Q') :
    Loeb.Converges (Loeb.draws R.μ) (paired (R.forecastKernel S P' Q')) F :=
  hf.transfer (count_square (R.conditioned P') (S.conditioned Q') h)
    (forecast_error_pair hn hp hq h hp' hq')

theorem forecast_power (hn : Tendsto n U atTop) (hp : R.Suitable P) (hq : S.Suitable Q)
    (h : S.μ = R.μ) (hf : Loeb.Converges (Loeb.draws R.μ) (paired (R.forecastKernel S P Q)) F)
    (Z : Observation R) (Y : Observation S) (E A : Event W) (d : ℕ) :
    Tendsto (fun i => Samples.corr (R.μ i) (R.μ i) (fun x y =>
      matchesAt (Z.forecasts.f i) (Y.forecasts.f i) x y ^ d) (mark E i) (mark A i)) U
      (𝓝 (∫ x in Loeb.lift (Loeb.box E A), F x ^ d ∂Loeb.pairLaw R.μ)) := by
  have ht := forecast_transfer hn hp hq h hf (P' := Z.cells) (Q' := Y.cells)
    ⟨Z,Z.cells.refl⟩ ⟨Y,Y.cells.refl⟩
  exact power_on (R := R.conditioned Z.cells) (S := S.conditioned Y.cells) h ht E A d

end Subthree.Frob.Lists
