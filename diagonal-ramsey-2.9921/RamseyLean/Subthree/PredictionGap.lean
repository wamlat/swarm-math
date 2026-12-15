import Subthree.SparseLabels

/-! Translate the two-draw prediction error into an entrywise
ℓ¹ comparison of the joint frequency matrices. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Ent
open scoped Topology

namespace Observe
variable {W L B : Type} [Fintype W] [DecidableEq W] [Fintype L] [Fintype B]
  {μ : Weights W} {z w : W → W} {f g : W → ℝ}

open Labels
variable {u : W → L → ℝ} {n k : ℕ} {C τ : ℝ} {r : W → W}

omit [DecidableEq W] in
lemma absolute (μ : Weights W) (f : W → ℝ) :
    |μ.mean f| ≤ μ.mean (fun i => |f i|) := by
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun i _ => by rw [abs_mul,abs_of_nonneg (μ.nonneg i)]

omit [DecidableEq W] [Fintype W] [Fintype L] in
lemma pair_monomial (u : W → L → ℝ) (l q : L) (b : Fin 0 → L) :
    monomial u (cons q (cons l b)) = fun i => u i l * u i q := by
  funext i
  simp only [monomial,prod_cons,Finset.univ_eq_empty,prod_empty,one_mul]

omit [Fintype L] in
lemma pair_gap (μ : Weights W) (z : W → W) (u : W → L → ℝ) (n : ℕ)
    (l q : L) (b : Fin 0 → L) :
    let v := estimates μ z u
    |joint μ n u u l q - joint μ n v v l q| ≤
      n * μ.mean (discrepancy μ z u (cons q (cons l b))) := by
  intro v
  have he := preserve μ z (fun j => u j l * u j q)
  unfold joint
  rw [← mul_sub,← he,← Weights.mean_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (absolute μ _).trans
  apply μ.mean_mono
  intro i
  rw [discrepancy,pair_monomial,pair_monomial]

def gap (M T : L → L → ℝ) := ∑ l, ∑ q, |M l q - T l q|

theorem error_second (μ : Weights W) (z : W → W) (u : W → L → ℝ) (n : ℕ) :
    let v := estimates μ z u
    gap (joint μ n u u) (joint μ n v v) ≤ n * totalError μ z u 2 := by
  intro v
  rw [gap,totalError,sum_tuples,sum_tuples]
  conv_rhs => rw [Fintype.sum_unique,mul_sum]
  apply sum_le_sum
  intro l _
  rw [mul_sum]
  exact sum_le_sum fun q _ => pair_gap μ z u n l q default

omit [Fintype L] in
lemma subtract_residual (μ : Weights W) (z : W → W) (u : W → L → ℝ) (n : ℕ)
    (l q : L) :
    let v := estimates μ z u
    let e := fun i l => u i l - v i l
    joint μ n e e l q = joint μ n u u l q - joint μ n v v l q := by
  intro v e
  have ht (x y : L) : μ.mean (fun i => v i x * v i y) =
      μ.mean (fun i => v i x * u i y) :=
    (project_known μ z (fun i => u i x)).test μ (fun i => u i y)
  have hv : μ.mean (fun i => u i l * v i q) = μ.mean (fun i => v i l * v i q) := by
    simp only [mul_comm (u _ l) (v _ q),mul_comm (v _ l) (v _ q)]
    exact (ht q l).symm
  unfold joint e
  simp only [sub_mul,mul_sub,Weights.mean_sub,hv,← ht]
  ring

end Observe
end Subthree
