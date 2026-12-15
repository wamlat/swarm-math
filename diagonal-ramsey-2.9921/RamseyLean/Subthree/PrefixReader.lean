import Subthree.RunUnionRoots

/-! Read a value at the leader with a specified ordinal. Set the value to zero after the end of the finite record. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}
variable {q j l d : ℕ}

abbrev Field (B : Input μ n) (q : ℕ) := ∀ i, Pos B q i → W i → W i → ℝ

def readAt (B : Input μ n) (q : ℕ) (f : Field B q) (l i : ℕ) (w : Pair W i) :=
  if h : l < (roots B q i w).card then
    f i ((enumerate B q i w).symm ⟨l,h⟩).val w.1 w.2 else 0

lemma read_before {a : Pos B q i} (ha : a ∈ roots B q i w) (f : Field B q) :
    readAt B q f (before B q i w a).card i w = f i a w.1 w.2 := by
  let e := enumerate B q i w
  rw [readAt,dite_eq_left (before_lt ha)]
  change f i (e.symm (e ⟨a,ha⟩)).val w.1 w.2 = _
  rw [e.symm_apply_apply]

lemma read_empty (f : Field B q) (hl : (snapshot B q i w).size ≤ l) :
    readAt B q f l i w = 0 :=
  dite_eq_right (not_lt.mpr hl)

lemma read_bound (f : Field B q) {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ l w v, |f i l w v| ≤ M) (l : ℕ) (w : Pair W i) :
    |readAt B q f l i w| ≤ M := by
  unfold readAt
  split
  · exact h _ _ _
  rwa [abs_zero]

end Subthree.Frob.Prefix
