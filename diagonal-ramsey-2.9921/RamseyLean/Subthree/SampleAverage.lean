import Subthree.SampleColumn

/-! The empirical average of a scalar test under a tilted product law has a controlled variance. -/
noncomputable section
namespace Subthree.Labels.Samples
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {u : W → L → ℝ} {v : V → L → ℝ}
  {n k m t : ℕ} {C D B M s η : ℝ}

def estimate (f : V → ℝ) (Y : Fin t → V) := (∑ j, f (Y j)) / t

omit [Fintype V] in
lemma estimate_bound {f : V → ℝ} (h : ∀ y, |f y| ≤ B) (ht : 0 < t)
    (Y : Fin t → V) : |estimate f Y| ≤ B := by
  unfold estimate
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) t),div_le_iff₀ (by positivity),mul_comm]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_sum (s := univ) fun j _ => h (Y j)

lemma estimate_mean (ν : Weights V) (f : V → ℝ) (ht : 0 < t) :
    (draws t ν).mean (estimate f) = ν.mean f := by
  unfold estimate
  simp only [div_eq_mul_inv,Weights.mean_right,Coupling.draws_sum]
  field_simp

lemma sum_square (ν : Weights V) (f : V → ℝ) (t : ℕ) :
    (draws t ν).mean (fun Y => (∑ j, f (Y j))^2) =
      (t:ℝ) * ν.mean (fun y => f y^2) + t*(t-1) * (ν.mean f)^2 := by
  induction t with
  | zero => simp [Weights.mean_const]
  | succ t ih =>
    rw [Coupling.draws_cons_mean]
    simp only [Fin.sum_univ_succ,Observe.cons,Fin.cons_zero,Fin.cons_succ,
      add_sq,Weights.mean_add,Weights.mean_const,Weights.mean_scale,
      Weights.mean_right,Coupling.draws_sum,ih,Nat.cast_succ]
    ring

end Subthree.Labels.Samples
