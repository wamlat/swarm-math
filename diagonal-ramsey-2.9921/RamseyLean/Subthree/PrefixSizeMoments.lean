import Subthree.LoebSquareBounds

/-! The sizes of the active and leader sets have square bounds after every fixed power. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}
variable {q j l d : ℕ}

lemma active_powers (B : Input μ n) (q k : ℕ) :
    Square (Loeb.draws μ) (fun i w => ((active B q i w).card:ℝ)^k) := by
  unfold active
  simp_rw [Lists.found_eq (binary B q true) (binary B q false)]
  exact Lists.count_powers (lists B q true) (lists B q false) rfl k

lemma root_powers (B : Input μ n) (q k : ℕ) :
    Square (Loeb.draws μ) (fun i w => ((roots B q i w).card:ℝ)^k) := by
  apply (active_powers B q k).dom
  apply Eventually.of_forall
  intro i w
  rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (card_le_card (roots_sub B q i w))) k

end Subthree.Frob.Prefix
