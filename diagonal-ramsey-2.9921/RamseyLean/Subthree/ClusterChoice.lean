import Subthree.ClusterTablesRun

/-! In a binary list the ordinary count of a label class is the cardinality of the selected matches. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {v : W → L → ℝ} {m r : ℕ} {D δ : ℝ} {M : L → L → ℝ}

def withinClass (u v : W → L → ℝ) (B : Set L) (w : W × W) :=
  (matchSet u v w).filter (· ∈ B)

omit [Fintype W] in
lemma Bits.class_entry (hu : Bits u) (hv : Bits v) (B : Set L) (w : W × W) (l : L) :
    inClass u B w.1 l * v w.2 l = if l ∈ withinClass u v B w then 1 else 0 := by
  rcases hu w.1 l with h|h <;> rcases hv w.2 l with g|g <;>
    by_cases hl : l ∈ B <;> simp [inClass,withinClass,mem_matchSet,score,h,g,hl]

omit [Fintype W] in
lemma Bits.class_count (hu : Bits u) (hv : Bits v) (B : Set L) (w : W × W) :
    matchesAt (inClass u B) v w.1 w.2 = ((withinClass u v B w).card:ℝ) := by
  unfold matchesAt
  simp_rw [hu.class_entry hv B w]
  rw [← sum_filter,show univ.filter (· ∈ withinClass u v B w) = withinClass u v B w by
    ext; simp,sum_const,nsmul_eq_mul,mul_one]

omit [Fintype W] in
lemma Bits.total_count (hu : Bits u) (hv : Bits v) (w : W × W) :
    matchesAt u v w.1 w.2 = ((matchSet u v w).card:ℝ) := by
  simpa [show inClass u Set.univ = u by funext x l; simp [inClass],withinClass] using hu.class_count hv Set.univ w

end Subthree.Labels
