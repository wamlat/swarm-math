import Subthree.WordFactorization

/-! Two different matched positions are linked when their larger joint frequency meets the pair threshold. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {v : W → L → ℝ} {m r : ℕ} {D δ : ℝ} {M : L → L → ℝ}

def peak (μ : Weights W) (u v : W → L → ℝ) (n : ℕ) (l q : L) :=
  max (joint μ n u u l q) (joint μ n v v l q)

def pairLevel (n : ℕ) := (n:ℝ) * barrier n 2

def link (M : L → L → ℝ) (δ : ℝ) (l q : L) := l = q ∨ δ ≤ M l q

def freePair (M : L → L → ℝ) (n : ℕ) (l q : L) := ¬link M (pairLevel n) l q

lemma pairLevel_zero : Tendsto pairLevel atTop (𝓝 0) := by
  apply ((Rates.slow_ell.pow 2).div_nat.zero).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  unfold pairLevel barrier
  norm_num
  field_simp

omit [Fintype L] in
lemma peak_symm (μ : Weights W) (u v : W → L → ℝ) (n : ℕ) (l q : L) :
    peak μ u v n l q = peak μ u v n q l := by
  rw [peak,peak,joint_swap μ n u u l q,joint_swap μ n v v l q]

omit [Fintype L] in
lemma free_iff (hn : 0 < n) (μ : Weights W) (u v : W → L → ℝ) (l q : L) :
    freePair (peak μ u v n) n l q ↔ l ≠ q ∧ apart μ u n l q ∧ apart μ v n l q := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  simp only [freePair,link,peak,not_or,not_le,max_lt_iff,joint,pairLevel,
    mul_lt_mul_iff_right₀ hp,apart,ne_eq]

end Subthree.Labels
