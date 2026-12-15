import Subthree.ClusterLocalBounds

/-! For almost every pair all sufficiently late stages have the correct local count. The same event works simultaneously for all tests. -/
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

variable [∀ i, Nonempty (W i)]

omit [∀ i, Nonempty (W i)] [∀ i, DecidableEq (L i)] in
lemma local_square (hu : R.Binary) (hv : S.Binary) (h : S.μ = R.μ)
    (P : ∀ i, L i → Finset (L i) → Prop) :
    Loeb.Square (Loeb.draws R.μ) (R.localCount S P) := by
  simpa only [pow_one] using below_powers R S h (local_range hu hv P) 1

theorem stages_exact (hu : R.Binary) (hv : S.Binary) (h : S.μ = R.μ)
    (hn : Tendsto n U atTop) :
    ∀ᵐ x ∂Loeb.pairLaw R.μ, ∀ᶠ r in atTop, ∀ᶠ i in U,
      ∀ P : ∀ j, L j → Finset (L j) → Prop,
        R.stageCount S r P i (x.val i) = R.localCount S P i (x.val i) := by
  filter_upwards [exact_zones R S h hn] with x hx
  filter_upwards [hx] with r hr
  filter_upwards [hr] with i hi
  exact stage_exact hu hv hi.1 hi.2

theorem stable (hu : R.Binary) (hv : S.Binary) (h : S.μ = R.μ)
    (hn : Tendsto n U atTop) (P : ∀ i, L i → Finset (L i) → Prop) :
    ∀ᵐ x ∂Loeb.pairLaw R.μ, ∀ᶠ r in atTop,
      Loeb.value (R.stageCount S r P) x = Loeb.value (R.localCount S P) x := by
  filter_upwards [stages_exact hu hv h hn,(local_square hu hv h P).converges] with x hx ht
  filter_upwards [hx] with r hr
  exact limit_eq (ht.congr' (hr.mono fun _ hi => (hi P).symm))

end Subthree.Frob.Lists
