import Subthree.RunOrderedApproximation

/-! A finite record at the extended prefix recovers the entire neighbourhood of an active position on the successful event. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}
variable {q j l d : ℕ}
variable {k : ℕ} {h : q ≤ r} {A : Set (Fin k → Mark r)}

def codeAt (B : Input μ n) (r a i : ℕ) (w : Pair W i) (u : Pos B r i) :=
  record ((lists B r true).larger (lists B r false) i) a
    ((lists B r true).f i) ((lists B r false).f i) w u

def decodeAt (B : Input μ n) (r a i : ℕ) (u : Pos B r i) (v : Patterns a) :=
  readGroup ((lists B r true).larger (lists B r false) i) a u v

def failure (B : Input μ n) (r a : ℕ) :=
  (lists B r true).failure (lists B r false) a

lemma decode_exact {a : ℕ} (ha : pairLevel (n i) ≤ Labels.radius a)
    (hw : w ∉ failure B r a i) {u : Pos B r i} (hu : u ∈ active B r i w) :
    decodeAt B r a i u (codeAt B r a i w u) = around B r i w u := by
  apply readGroup_exact (binary B r true i) _ ha hu
  exact of_not_not hw

end Subthree.Frob.Prefix
