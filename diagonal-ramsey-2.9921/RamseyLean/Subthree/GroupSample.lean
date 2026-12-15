import Subthree.GroupTight

/-! The graph pair itself supplies all count coordinates. The same coordinates can be included on any larger joint sample. -/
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

def groups (R S : Lists W L n) (z : ∀ i, L i ↪ ℕ) (tag : ∀ i, Finset (L i) → A)
    (x : Point (Pair W)) (a : A) :=
  fixedValue (R.multiplicity S z tag a) x

omit [∀ i, Nonempty (W i)] in
theorem groups_meas (R S : Lists W L n) (z : ∀ i, L i ↪ ℕ) (tag : ∀ i, Finset (L i) → A) :
    Measurable (R.groups S z tag) :=
  Measurable.of_eval fun _ => fixed_meas _

theorem record_groups (hu : R.Binary) (hv : S.Binary) (h : S.μ = R.μ)
    (z : ∀ i, L i ↪ ℕ) (tag : ∀ i, Finset (L i) → A) (a : A) :
    Recorded R.μ (R.groups S z tag) (R.multiplicity S z tag a) (fun ω => ω a) :=
  ⟨measurable_pi_apply a,fixed_nat (s := R.multiplicity S z tag a)
    (local_square hu hv h (kind z tag a))⟩

end Subthree.Frob.Lists
