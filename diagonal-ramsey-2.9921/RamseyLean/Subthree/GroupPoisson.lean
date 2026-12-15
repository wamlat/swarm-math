import Subthree.PointLaw

/-! For binary lists, conditional on a prepared pair of row types the group counts are independent Poisson variables for every countable set of marks. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Cells MeasureTheory
variable {S : Lists W L n}
variable {i r : ℕ} {w : Loeb.Pair W i} {A J : Type}
  {z : ∀ i, L i ↪ ℕ} {tag : ∀ i, Finset (L i) → A}
open Loeb Tensor.Rooted
variable [∀ i, Nonempty (W i)]
  {p : ℕ → Level W} {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  {Y : Point (Pair W) → Ω} {N : A → Ω → ℕ} [Fintype J] {t : J → A}
variable [∀ i, DecidableEq (L i)] [∀ i, DecidableEq (W i)]

theorem poisson_groups [Countable A] (hu : R.Binary) (hv : S.Binary) (h : S.μ = R.μ)
    (hn : Tendsto n U atTop) (hm : Monotone p) (hy : AEMeasurable Y (pairLaw R.μ))
    (hr : ∀ a, TestReady R S (kind z tag a) p)
    (hc : ∀ a, Recorded R.μ Y (R.multiplicity S z tag a) (N a)) :
    ∀ᵐ x ∂typesLaw R.μ p, Poisson.IndependentCounts (kernel R.μ p Y x) N :=
  (group_law hu hv h hn hm hy hr hc).mono fun _ hx => hx.poisson

theorem prepare_poisson [Countable A] (hu : R.Binary) (hv : S.Binary)
    (h : S.μ = R.μ) (hn : Tendsto n U atTop)
    (z : ∀ i, L i ↪ ℕ) (tag : ∀ i, Finset (L i) → A) :
    ∃ q : A × ℕ × ℕ → Level W, ∀ p : ℕ → Level W, Monotone p →
      (∀ k, ∀ᶠ n in atTop, q k ≤ p n) →
      ∀ᵐ x ∂typesLaw R.μ p, Poisson.IndependentCounts (kernel R.μ p (R.groups S z tag) x)
        (fun a ω => ω a) := by
  obtain ⟨q,hq⟩ := conditional_groups hu hv h hn z tag
  exact ⟨q,fun p hm hp => (hq p hm hp).mono fun _ hx => hx.poisson⟩

end Subthree.Frob.Lists
