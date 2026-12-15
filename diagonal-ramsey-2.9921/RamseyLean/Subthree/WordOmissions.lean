import Subthree.WordPairs

/-! The light part of the omitted mass is at most its cardinality times the squared barrier. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable {V : Type} [Fintype V] {ν : Weights V} {v : V → L → ℝ}
  {m e : ℕ} {D H : ℝ} {G : L → L → Prop}

def lightBill (k e : ℕ) (H : ℝ) (n : ℕ) :=
  ((↑(e+2):ℝ)^2 * ((k:ℝ)^e * H) * (Rates.ell n ^ (2*(e+1)))^2) / n

lemma lightBill_zero (k e : ℕ) (H : ℝ) : Tendsto (lightBill k e H) atTop (𝓝 0) :=
  ((Rates.Slow.constant _).mul ((Rates.slow_ell.pow _).pow _)).div_nat.zero

lemma Family.omitted_cost (hf : Family μ u n k C) (e : ℕ) (hg : holes G ≤ H*(n:ℝ)^3) :
    ((omitted G (e+2)).card:ℝ) * barrier n (e+2) ^ 2 ≤ lightBill k e H n := by
  have hn := hf.power
  apply le_trans (mul_le_mul_of_nonneg_right (omitted_card G e) (sq_nonneg _))
  have hs : (Fintype.card L:ℝ) ≤ (k:ℝ)*n^2 := by exact_mod_cast hf.size
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hs e) hg (holes_nn _) (by positivity))
    (by positivity)) (sq_nonneg _)).trans
  unfold barrier lightBill
  rw [show e+2-1 = e+1 by omega,pow_add (n:ℝ),mul_pow,pow_right_comm (n:ℝ) 2 e]
  apply le_of_eq
  field_simp

end Subthree.Labels
