import Subthree.TwoRowMean

/-! Each row sends one bit for simultaneous activity of the candidate positions and one neighbourhood code per position. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}
variable {q j l d : ℕ}
variable {k : ℕ} {h : q ≤ r} {A : Set (Fin k → Mark r)}

abbrev Alphabet (k a : ℕ) := Bool × (Fin k → Code a)

def rowTag (B : Input μ n) (h : q ≤ r) (a i : ℕ) (b : Bool)
    (u : Fin k → Pos B q i) (v : W i) : Alphabet k a :=
  (decide (∀ l, (lists B q b).f i v (u l) = 1),
    fun l => encodeRow ((lists B r true).larger (lists B r false) i) a
      (embed B h i (u l)) ((lists B r b).f i v))

lemma tag_active (B : Input μ n) (h : q ≤ r) (a i : ℕ) (w : Pair W i)
    (u : Fin k → Pos B q i) :
    (rowTag B h a i true u w.1).1 = true ∧ (rowTag B h a i false u w.2).1 = true ↔
      ∀ l, u l ∈ active B q i w := by
  simp only [rowTag,decide_eq_true_eq,active,Lists.found,matched_iff (binary B q true i),
    forall_and]

lemma tag_data (B : Input μ n) (h : q ≤ r) (a i : ℕ) (w : Pair W i)
    (u : Fin k → Pos B q i) :
    (fun l => ((rowTag B h a i true u w.1).2 l,(rowTag B h a i false u w.2).2 l)) =
      tupleCode B h a i w u := rfl

end Subthree.Frob.Prefix
