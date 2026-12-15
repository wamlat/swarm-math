import Subthree.WordMixedSquare

/-! Each of a finite set of observations and one extra test bit can be made available at once. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Cells
open scoped Matrix.Norms.Frobenius
variable {S : Lists W L n} {G : ∀ i, L i → L i → Prop}
  [∀ i, DecidableEq (W i)] {P Q : Partition W n}

theorem observe_with [∀ i, DecidableEq (L i)] (R : Lists W L n) (E : Event W)
    (P : Fin d → Partition W n) :
    ∃ Z : Observation R, (∀ j, Z.cells.Finer (P j)) ∧
      ∀ᶠ i in U, Known (Z.z i) (mark E i) := by
  obtain ⟨T,ht⟩ := observe_event R E
  obtain ⟨Q,hq,ha⟩ := T.cells.finite univ P
  obtain ⟨b,hb,h⟩ := Q.size_bound
  obtain ⟨Z,hz,_⟩ := R.observe Q.part hb h
  have he : Z.cells.Finer Q := by
    filter_upwards [Z.accurate] with i hi
    have hu := hi.finer
    rw [hz] at hu
    exact hu
  refine ⟨Z,fun j => he.trans (ha j (mem_univ _)),?_⟩
  filter_upwards [he.trans hq,ht] with i hi hj using hj.finer hi

end Subthree.Frob.Lists
