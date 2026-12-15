import Subthree.WordMixedMoments

/-! Countably many levels suffice to supply a measurable forecast for a pair of lists on every further refinement. -/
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

def Ready (R S : Lists W L n) (p : ℕ → Level W) :=
  ∃ (P Q : Partition W n) (g : Loeb.Types p → ℝ), R.Suitable P ∧ S.Suitable Q ∧
    Measurable g ∧ Loeb.Converges (Loeb.draws R.μ) (paired (R.forecastKernel S P Q))
      (fun x => g (Loeb.project p x))

theorem prepare (R S : Lists W L n) (hn : Tendsto n U atTop) (h : S.μ = R.μ) :
    ∃ q : ℕ → Level W, ∀ p : ℕ → Level W, (∀ m, ∀ᶠ n in atTop, q m ≤ p n) → Ready R S p := by
  obtain ⟨P,_,hp⟩ := R.extend (blank W n)
  obtain ⟨Q,_,hq⟩ := S.extend (blank W n)
  obtain ⟨q,hq'⟩ := forecast_visible R S P Q hn h
  refine ⟨q, fun p hh => ?_⟩
  obtain ⟨g,hg,ht⟩ := hq' p hh
  exact ⟨P,Q,g,hp,hq,hg,ht⟩

theorem Ready.conditional (hr : Ready R S p)
    (hn : Tendsto n U atTop) (h : S.μ = R.μ) (hm : Monotone p)
    (hy : AEMeasurable Y (Loeb.pairLaw R.μ)) (hf : Measurable f)
    (hj : Loeb.Converges (Loeb.draws R.μ) (paired (R.matchKernel S)) (fun x => f (Y x))) :
    ∃ g : Loeb.Types p → ℝ, Measurable g ∧
      ∀ᵐ z ∂Loeb.typesLaw R.μ p, Integrable f (Loeb.kernel R.μ p Y z) ∧
        (∫ ω, f ω ∂Loeb.kernel R.μ p Y z) = g z := by
  obtain ⟨_,_,g,hp,hq,hg,ht⟩ := hr
  exact ⟨g,hg,forecast_mean hn hp hq h hm hy hg ht hf hj⟩

end Subthree.Frob.Lists
