import Subthree.GroupSample

/-! For every prepared sequence of types the actual counts of the marked groups have the full conditional factorial law. -/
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

theorem prepare_groups (R S : Lists W L n) (h : S.μ = R.μ) (hn : Tendsto n U atTop)
    (z : ∀ i, L i ↪ ℕ) (tag : ∀ i, Finset (L i) → A) :
    ∃ q : A × ℕ × ℕ → Level W, ∀ p : ℕ → Level W,
      (∀ k, ∀ᶠ n in atTop, q k ≤ p n) → ∀ a, TestReady R S (kind z tag a) p := by
  choose q hq using fun a => prepare_test R S h hn (kind z tag a)
  exact ⟨fun k => q k.1 k.2,fun p hp a => hq a p (fun j => hp (a,j))⟩

theorem conditional_groups [Countable A] (hu : R.Binary) (hv : S.Binary)
    (h : S.μ = R.μ) (hn : Tendsto n U atTop)
    (z : ∀ i, L i ↪ ℕ) (tag : ∀ i, Finset (L i) → A) :
    ∃ q : A × ℕ × ℕ → Level W, ∀ p : ℕ → Level W, Monotone p →
      (∀ k, ∀ᶠ n in atTop, q k ≤ p n) →
      ∀ᵐ x ∂typesLaw R.μ p, Poisson.FactorialLaw (kernel R.μ p (R.groups S z tag) x)
        (fun a ω => ω a) := by
  obtain ⟨q,hq⟩ := prepare_groups R S h hn z tag
  exact ⟨q,fun p hm hp => group_law hu hv h hn hm (R.groups_meas S z tag).aemeasurable
    (hq p hp) (record_groups hu hv h z tag)⟩

end Subthree.Frob.Lists
