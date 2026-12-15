import Subthree.ClusterCode

/-! For binary lists the pair of codes recovers all matches in the stage neighbourhood. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {v : W → L → ℝ} {m r : ℕ} {D δ : ℝ} {M : L → L → ℝ}

def Bits (u : W → L → ℝ) := ∀ x l, u x l = 0 ∨ u x l = 1

def record (M : L → L → ℝ) (r : ℕ) (u v : W → L → ℝ) (w : W × W) (l : L) :
    Patterns r := (encodeRow M r l (u w.1),encodeRow M r l (v w.2))

def readGroup (M : L → L → ℝ) (r : ℕ) (l : L) (c : Patterns r) :=
  decodeRow M r l c.1 ∩ decodeRow M r l c.2

omit [Fintype W] in
lemma matched_iff (hu : Bits u) (w : W × W) (l : L) :
    l ∈ matchSet u v w ↔ u w.1 l = 1 ∧ v w.2 l = 1 := by
  rw [mem_matchSet,score]
  rcases hu w.1 l with h|h <;> simp [h]

omit [Fintype W] in
lemma readGroup_eq (hu : Bits u) (w : W × W) (M : L → L → ℝ) (r : ℕ) (l : L) :
    readGroup M r l (record M r u v w l) = (zone M r l) ∩ matchSet u v w := by
  ext q
  simp only [readGroup,record,decode_encode,mem_inter,mem_filter,matched_iff hu]
  tauto

omit [Fintype W] in
lemma readGroup_exact (hu : Bits u) {w : W × W}
    (h : Clustered M n r (matchSet u v w)) (hr : pairLevel n ≤ radius r)
    {l : L} (hl : l ∈ matchSet u v w) :
    readGroup M r l (record M r u v w l) =
      (matchSet u v w).filter (link M (pairLevel n) l) := by
  rw [readGroup_eq hu]
  ext q
  by_cases hq : q ∈ matchSet u v w
  · simp only [mem_inter,mem_filter,hq,h.zone_iff hr hl hq,true_and,and_true]
  simp [hq]

end Subthree.Labels
