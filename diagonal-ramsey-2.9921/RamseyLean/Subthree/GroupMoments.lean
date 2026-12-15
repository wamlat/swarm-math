import Subthree.GroupRecordedProduct

/-! For any disjoint finite collection of marks the conditional mixed falling factorial moments equal the corresponding products of first moments. -/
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

theorem factorial_moments (hu : R.Binary) (hv : S.Binary) (h : S.μ = R.μ)
    (hn : Tendsto n U atTop) (hm : Monotone p) (hy : AEMeasurable Y (pairLaw R.μ))
    (hr : ∀ a, TestReady R S (kind z tag a) p)
    (hc : ∀ a, Recorded R.μ Y (R.multiplicity S z tag a) (N a))
    (ht : Function.Injective t) (s : Fin d → J) :
    ∀ᵐ x ∂typesLaw R.μ p,
    let ν := kernel R.μ p Y x
    Integrable (fun ω => factorialProduct s (fun j => N (t j) ω)) ν ∧
    (∫ ω, factorialProduct s (fun j => N (t j) ω) ∂ν) =
      ∏ j, ∫ ω, (N (t (s j)) ω:ℝ) ∂ν := by
  have he := local_factor (B := fun j => kind z tag (t (s j)))
    (D := fun j ω => (N (t (s j)) ω:ℝ)) hu hv h hn hm hy
    (fun j => hr _) (selection_read ht s hc) (fun j => (hc _).count)
  exact he.mono fun _ hi => ⟨hi.1,hi.2.2⟩

end Subthree.Frob.Lists
