import Subthree.GroupMixed

/-! Countably many possible marks give a single full set of fibres on which the entire factorial law holds. -/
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

theorem group_law [Countable A] (hu : R.Binary) (hv : S.Binary) (h : S.μ = R.μ)
    (hn : Tendsto n U atTop) (hm : Monotone p) (hy : AEMeasurable Y (pairLaw R.μ))
    (hr : ∀ a, TestReady R S (kind z tag a) p)
    (hc : ∀ a, Recorded R.μ Y (R.multiplicity S z tag a) (N a)) :
    ∀ᵐ x ∂typesLaw R.μ p, Poisson.FactorialLaw (kernel R.μ p Y x) N := by
  have hi (a : A) := (hc a).count.integrable (local_square hu hv h (kind z tag a)) p hy
  have ht (T : Finset A) := group_moments hu hv h hn hm hy hr hc
    (t := fun a : ↥T => a.val) Subtype.val_injective
  filter_upwards [ae_all_iff.mpr hi,ae_all_iff.mpr ht] with x hx he
  exact ⟨fun a => (hc a).meas,hx,he⟩

end Subthree.Frob.Lists
