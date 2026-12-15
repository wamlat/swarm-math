import Subthree.ListEstimates

/-! The Frobenius estimate of §8. No independence between the two
lists on one row is needed. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Weighted Finset

namespace Labels
variable {W I J : Type} [Fintype W] {μ : Weights W}
  {n k m : ℕ} {C D : ℝ} {f : W → I → ℝ} {h : W → J → ℝ}

def joint (μ : Weights W) (n : ℕ) (f : W → I → ℝ) (h : W → J → ℝ) (l : I) (q : J) :=
  (n:ℝ) * μ.mean (fun i => f i l * h i q)

lemma joint_swap (μ : Weights W) (n : ℕ) (f : W → I → ℝ) (h : W → J → ℝ) (l : I) (q : J) :
    joint μ n f h l q = joint μ n h f q l := by simp only [joint,mul_comm (f _ l)]

lemma joint_sums (μ : Weights W) (n : ℕ) (f : W → I → ℝ) (h : W → J → ℝ)
    (l : I) (T : Finset J) :
    ∑ q ∈ T, joint μ n f h l q = n * μ.mean (fun i => f i l * partialSum h T i) := by
  simp only [joint,partialSum,mul_sum,mean_fin]

lemma mean_square (μ : Weights W) (u : W → ℝ) :
    μ.mean (fun i => μ.mean (fun v => u i * u v)) = (μ.mean u)^2 := by
  simp only [Weights.mean_scale,Weights.mean_right,pow_two]

variable [Fintype I] [Fintype J]

theorem frobenius (μ : Weights W) (n : ℕ) (f : W → I → ℝ) (h : W → J → ℝ) :
    ∑ l, ∑ q, (joint μ n f h l q)^2 =
      (n:ℝ)^2 * μ.avg (fun i v => matchesAt f f i v * matchesAt h h i v) := by
  have he (i v : W) : matchesAt f f i v * matchesAt h h i v =
      ∑ l, ∑ q, (f i l * h i q) * (f v l * h v q) := by
    unfold matchesAt
    rw [sum_mul]
    apply sum_congr rfl
    intro l _
    rw [mul_sum]
    exact sum_congr rfl fun q _ => mul_mul_mul_comm _ _ _ _
  rw [Weights.avg_rows]
  simp only [he,mean_fin,joint,mul_pow,mul_sum]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro q _
  rw [mean_square μ (fun i => f i l * h i q)]

lemma Family.joint_bound (hf : Family μ f n k C) (hh : Family μ h n m D) (l : I) (q : J) :
    0 ≤ joint μ n f h l q ∧ joint μ n f h l q ≤ C := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hf.power
  refine ⟨mul_nonneg hp.le (μ.mean_nonneg fun i => mul_nonneg (hf.nonneg i l) (hh.nonneg i q)),?_⟩
  rw [joint,← le_div_iff₀' hp]
  exact (μ.mean_mono fun i => mul_le_of_le_one_right (hf.nonneg i l) (hh.one i q)).trans
    (hf.rare l)

def massBound (k : ℕ) (C : ℝ) := momentBound (speed (k*C)) (1+4*(k:ℝ)) 2

variable [DecidableEq I] [DecidableEq J]

lemma Family.match_square (hf : Family μ f n k C) :
    μ.avg (fun i v => (matchesAt f f i v)^2) ≤ massBound k C := by
  rw [Weights.avg_rows]
  exact μ.mean_le fun i => hf.match_moment hf i 2

theorem Family.frobenius_bound (hf : Family μ f n k C) (hh : Family μ h n m D) :
    ∑ l, ∑ q, (joint μ n f h l q)^2 ≤ (n:ℝ)^2 * ((massBound k C + massBound m D)/2) := by
  rw [frobenius]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have he (i v) : matchesAt f f i v * matchesAt h h i v ≤
      (1/2) * ((matchesAt f f i v)^2 + (matchesAt h h i v)^2) := by
    nlinarith only [sq_nonneg (matchesAt f f i v - matchesAt h h i v)]
  apply (μ.avg_mono he).trans
  rw [Weights.avg_scale,Weights.avg_add]
  linarith only [hf.match_square,hh.match_square]

end Labels
end Subthree
