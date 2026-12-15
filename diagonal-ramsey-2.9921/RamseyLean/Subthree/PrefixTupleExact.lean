import Subthree.PrefixStageTuple

/-! The decoded predicate imposes exactly the leader condition and the required mark test, including multiplicities. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}
variable {q j l d : ℕ}
variable {k : ℕ} {h : q ≤ r} {A : Set (Fin k → Mark r)}

lemma first_iff (h : q ≤ r) {u : Pos B q i} (hu : u ∈ active B q i w) :
    Lists.firstIn (order B r) i (embed B h i u) (around B r i w (embed B h i u)) ↔
      u ∈ roots B q i w := by
  rw [← roots_extend h w u]
  unfold roots
  rw [Lists.mem_leaders]
  exact (and_iff_right ((active_extend h w u).mpr hu)).symm

lemma inspect_exact (h : q ≤ r) (A : Set (Fin k → Mark r)) {a : ℕ}
    (ha : pairLevel (n i) ≤ Labels.radius a) (hw : w ∉ failure B r a i)
    {u : Fin k → Pos B q i} (hu : ∀ l, u l ∈ active B q i w) :
    inspectTuple B h A a i u (tupleCode B h a i w u) ↔
    (∀ l, u l ∈ roots B q i w) ∧ extensionMark B h i w ∘ u ∈ A := by
  have he (l : Fin k) := decode_exact ha hw ((active_extend h w _).mpr (hu l))
  simp only [inspectTuple,tupleCode,Function.comp_apply,he,first_iff h (hu _)]
  rfl

end Subthree.Frob.Prefix
