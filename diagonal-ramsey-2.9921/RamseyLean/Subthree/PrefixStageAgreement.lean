import Subthree.PrefixTupleExact

/-! Off the rare failure set the stage selects exactly the true ordered tuples. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}
variable {q j l d : ℕ}
variable {k : ℕ} {h : q ≤ r} {A : Set (Fin k → Mark r)}

theorem stage_agrees (h : q ≤ r) (A : Set (Fin k → Mark r)) {a : ℕ}
    (ha : pairLevel (n i) ≤ Labels.radius a) (hw : w ∉ failure B r a i) :
    stageTuples B h A a i w = tested B h A i w := by
  ext u
  rw [stageTuples,mem_filter,mem_choices,tested,mem_markedChoices]
  constructor
  · rintro ⟨⟨hu,hv⟩,hp⟩
    obtain ⟨hr,ht⟩ := (inspect_exact h A ha hw hu).mp hp
    exact ⟨⟨hr,hv⟩,ht⟩
  rintro ⟨⟨hr,hv⟩,ht⟩
  have hu (l) := roots_sub B q i w (hr l)
  exact ⟨⟨hu,hv⟩,(inspect_exact h A ha hw hu).mpr ⟨hr,ht⟩⟩

end Subthree.Frob.Prefix
