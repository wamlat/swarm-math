import Subthree.HeavyExtend

/-! The extension estimate for arbitrary families of ordered words, by two applications of Cauchy–Schwarz. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}

def momentCap (k d : ℕ) (C : ℝ) := momentBound (speed (k*C)) (1+4*(k:ℝ)) d

theorem Family.extend_bound (hf : Family μ u n k C) (S : Finset (Fin d → L))
    (i : Fin (d+1)) :
    massOf μ u (extensions S i) ≤ √(massOf μ u S * momentCap k (d+2) C) := by
  let T := (univ : Finset (Fin (d+2) → L))
  have hp (x y : W) : 0 ≤ shared u T x y := (hf.shared_range T x y).1
  apply le_trans _ (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (hf.moments (d+2)) (massOf_pos μ u S)))
  apply Real.le_sqrt_of_sq_le
  rw [mass_avg,mass_avg,mass_avg,Weights.avg_rows,Weights.avg_rows,Weights.avg_rows]
  apply squared_mean μ (fun x => μ.mean_nonneg (fun y => (hf.shared_range S x y).1))
    (fun x => μ.mean_nonneg (hp x))
  intro x
  apply squared_mean μ (fun y => (hf.shared_range S x y).1) (hp x)
  intro y
  rw [shared_extensions,shared_full,mul_pow,pow_add,← mul_assoc,sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hf.shared_range S x y).2 (hf.shared_range S x y).1)
    (sq_nonneg _)

end Subthree.Labels
