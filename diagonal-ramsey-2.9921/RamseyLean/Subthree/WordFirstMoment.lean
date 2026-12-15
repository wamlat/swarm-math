import Subthree.WordFirst

/-! Every suitable forecast visible to the row types is the conditional mean of the count, independent of the other observations retained. -/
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
open ProbabilityTheory Tensor.Rooted
variable {p : ℕ → Level W}
  {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  {Y : Loeb.Point (Loeb.Pair W) → Ω} {f : Ω → ℝ} {g : Loeb.Types p → ℝ}

theorem forecast_rectangle (hn : Tendsto n U atTop)
    (hp : R.Suitable P) (hq : S.Suitable Q) (h : S.μ = R.μ)
    (hf : Loeb.Converges (Loeb.draws R.μ) (paired (R.forecastKernel S P Q)) F)
    (E A : Event W) :
    Tendsto (fun i => (Loeb.draws R.μ i).mean (Loeb.masked (Loeb.box E A)
      (paired (R.matchKernel S)) i)) U
      (𝓝 (∫ x in Loeb.lift (Loeb.box E A), F x ∂Loeb.pairLaw R.μ)) := by
  obtain ⟨Z,hz⟩ := observe_event R E
  obtain ⟨Y,hy⟩ := observe_event S A
  have ht := forecast_power hn hp hq h hf Z Y E A 1
  simp only [pow_one] at ht
  apply ht.congr'
  filter_upwards [hz,hy] with i hi hj
  rw [corr_box]
  have he := corr_first (R.μ i) (S.μ i) (R.f i) (S.f i) hi hj
  change Samples.corr _ _ (R.matchKernel S i) _ _ =
    Samples.corr _ _ (matchesAt (Z.forecasts.f i) (Y.forecasts.f i)) _ _ at he
  rw [h] at he
  exact he.symm

theorem forecast_mean (hn : Tendsto n U atTop) (hp : R.Suitable P) (hq : S.Suitable Q)
    (h : S.μ = R.μ) (hm : Monotone p) (hy : AEMeasurable Y (Loeb.pairLaw R.μ))
    (hb : Measurable g) (hf : Loeb.Converges (Loeb.draws R.μ) (paired (R.forecastKernel S P Q))
      (fun x => g (Loeb.project p x))) (hmf : Measurable f)
    (hj : Loeb.Converges (Loeb.draws R.μ) (paired (R.matchKernel S)) (fun x => f (Y x))) :
    ∀ᵐ z ∂Loeb.typesLaw R.μ p, Integrable f (Loeb.kernel R.μ p Y z) ∧
      (∫ ω, f ω ∂Loeb.kernel R.μ p Y z) = g z := by
  have hs := count_square R S h
  have hi := hf.integrable (count_square (R.conditioned P) (S.conditioned Q) h).first.choose_spec
  apply Loeb.conditional_match hm hy hmf (hj.integrable hs.first.choose_spec) hb hi
  intro E A
  exact tendsto_nhds_unique (hj.on_event hs (Loeb.box E A))
    (forecast_rectangle hn hp hq h hf E A)

end Subthree.Frob.Lists
