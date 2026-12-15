import Subthree.PivotConditional

/-! Independence of the pivots gives the required lower bound and factors their second moment. -/
noncomputable section
namespace Subthree.Weighted
open Overlaps Real Filter Finset Ent Observe Frob.Coupling
open scoped Topology
namespace Pivot
variable {W V U : Type} [Fintype W] [Fintype V] [Fintype U]
  {μ σ : Weights W} {ν : Weights V} {L : W → V → ℝ}
  {n r u δ c t D a b : ℝ} {k : ℕ} {w : V → ℝ}

def mgf (σ : Weights W) (ν : Weights V) (L : W → V → ℝ) (r c t : ℝ) :=
  σ.avg (fun i j => exp ((c/4) * (t * gram ν L r i j)))

theorem lower (σ : Weights W) (ν : Weights V) (L : W → V → ℝ) (r c t : ℝ) (k : ℕ) :
    mgf σ ν L r c t ^ k ≤ (draws k σ).mean (fun x => σ.mean (weight ν L r c t x)) := by
  rw [mgf,Weights.avg_rows,Weights.mean_comm (draws k σ)]
  apply (Observe.mean_power σ (fun i => σ.mean_nonneg fun _ => (exp_pos _).le) k).trans_eq
  apply congrArg σ.mean
  funext i
  simp only [weight,linear,mul_sum]
  exact (draws_exp σ k (fun j => (c/4) * (t * gram ν L r i j))).symm

def safe (u δ c t : ℝ) : Prop := |t| ≤ c/4 ∧ c/2 * |t| ≤ rate u δ c / (2/c)

theorem price_square (h : Input μ ν L n r u δ c) (ht : safe u δ c t)
    (d : Density σ μ D) (k : ℕ) :
    (draws k σ).mean (fun x => energy σ (weight ν L r c t x)) ≤
      (exp D * rowBudget u δ)^k := by
  rw [show (fun x : Fin k → W => energy σ (weight ν L r c t x)) =
    fun x => σ.mean (fun i => (weight ν L r c t x i)^2) from rfl,
    Weights.mean_comm (draws k σ)]
  apply σ.mean_le
  intro i
  have he (x : Fin k → W) : weight ν L r c t x i ^ 2 =
      exp (∑ j, c/2 * (t * gram ν L r i (x j))) := by
    rw [weight,← Real.exp_nat_mul,← mul_sum,linear]
    push_cast
    ring_nf
  simp_rw [he]
  rw [draws_exp σ k (fun j => c/2 * (t * gram ν L r i j))]
  apply pow_le_pow_left₀ (σ.mean_nonneg fun _ => (exp_pos _).le)
  apply (transfer d (fun _ => (exp_pos _).le)).trans
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply le_trans _ (h.control.1.tail i)
  apply μ.mean_mono
  intro j
  rw [Real.exp_le_exp]
  apply (mul_le_mul_of_nonneg_left (le_abs_self _) (half_pos h.tests.param).le).trans
  rw [abs_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)

end Pivot
end Subthree.Weighted

