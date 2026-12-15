import Subthree.ClusterCopyRelation

/-! Encode the subset of each stage neighbourhood seen by one row in an alphabet independent of the graph size. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {v : W → L → ℝ} {m r : ℕ} {D δ : ℝ} {M : L → L → ℝ}

abbrev Code (r : ℕ) := Fin (2^(zoneSize r))

abbrev Patterns (r : ℕ) := Code r × Code r

def zoneCode (M : L → L → ℝ) (r : ℕ) (l : L) : ↥(zone M r l).powerset ↪ Code r :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_coe,card_powerset,Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) (zone_card M r l)))

def encodeRow (M : L → L → ℝ) (r : ℕ) (l : L) (f : L → ℝ) : Code r :=
  zoneCode M r l ⟨(zone M r l).filter (fun q => f q = 1),
    mem_powerset.mpr (filter_subset _ _)⟩

def decodeRow (M : L → L → ℝ) (r : ℕ) (l : L) (c : Code r) : Finset L :=
  Function.extend (zoneCode M r l) Subtype.val (fun _ => ∅) c

lemma decode_encode (M : L → L → ℝ) (r : ℕ) (l : L) (f : L → ℝ) :
    decodeRow M r l (encodeRow M r l f) = (zone M r l).filter (fun q => f q = 1) :=
  (zoneCode M r l).injective.extend_apply Subtype.val (fun _ => ∅) _

end Subthree.Labels
