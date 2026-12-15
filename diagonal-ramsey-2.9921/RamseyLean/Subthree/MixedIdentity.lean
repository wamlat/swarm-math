import Subthree.InformationRates

/-! A cross term is a pairing of the two second-moment matrices,
even if the arrays are on distinct probability spaces. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Labels Observe
open scoped Topology

namespace Mixed
variable {W V L : Type} [Fintype W] [Fintype V] [Fintype L]
  {μ : Weights W} {ν : Weights V} {f : W → L → ℝ} {g : V → L → ℝ}
  {n k m : ℕ} {C D τ : ℝ}

def sumSq (S : L → L → ℝ) := ∑ i, ∑ j, (S i j)^2

def dot (S T : L → L → ℝ) := ∑ i, ∑ j, S i j*T i j

def entryEnergy (μ : Weights W) (ν : Weights V) (f : W → L → ℝ) (g : V → L → ℝ) :=
  μ.mean fun i => ν.mean (fun j => matchesAt f g i j ^ 2)

lemma sumSq_nn (S : L → L → ℝ) : 0 ≤ sumSq S :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma dot_bound (S T : L → L → ℝ) : dot S T ^ 2 ≤ sumSq S * sumSq T := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun i _ => sum_nonneg fun _ _ => sq_nonneg _
  · exact fun i _ => sum_nonneg fun _ _ => sq_nonneg _
  intro i _
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun _ _ => sq_nonneg _
  · exact fun _ _ => sq_nonneg _
  intro j _
  exact (mul_pow _ _ _).le

omit [Fintype W] [Fintype V] in
lemma match_squared (f : W → L → ℝ) (g : V → L → ℝ) (i : W) (j : V) :
    matchesAt f g i j ^ 2 =
      ∑ l, ∑ q, (f i l*f i q)*(g j l*g j q) := by
  rw [matchesAt,pow_two,sum_mul]
  apply sum_congr rfl
  intro l _
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

theorem identity (μ : Weights W) (ν : Weights V) (n : ℕ) (f : W → L → ℝ) (g : V → L → ℝ) :
    (n:ℝ)^2 * entryEnergy μ ν f g = dot (joint μ n f f) (joint ν n g g) := by
  simp only [entryEnergy,dot,joint,match_squared,mean_fin,Weights.mean_scale,
    Weights.mean_right,mul_sum]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro q _
  ring

def remainder (S T : L → L → ℝ) (ω : ℝ) (i j : L) :=
  S i j - T i j - level ω (S i j)

def selected (S T : L → L → ℝ) (ω : ℝ) (i j : L) :=
  if ω ≤ S i j then T i j else 0

lemma decomposition (S T P : L → L → ℝ) (ω : ℝ) :
    dot (fun i j => S i j-T i j) P =
    dot (remainder S T ω) P + dot S (selected S P ω) := by
  simp only [dot,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold remainder level selected
  split <;> ring

lemma selected_sq (S P : L → L → ℝ) (ω : ℝ) :
    sumSq (selected S P ω) = exposed S P ω := by
  unfold sumSq exposed onSet
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold selected
  split <;> simp

theorem split_bound (S T P : L → L → ℝ) (ω : ℝ) :
    dot (fun i j => S i j-T i j) P ^ 2 ≤
      2*(Residual.error S T ω * sumSq P + sumSq S * exposed S P ω) := by
  have h₁ := dot_bound (remainder S T ω) P
  have h₂ := dot_bound S (selected S P ω)
  rw [selected_sq] at h₂
  rw [decomposition S T P ω]
  have he : sumSq (remainder S T ω) = Residual.error S T ω := rfl
  rw [he] at h₁
  nlinarith only [h₁,h₂,sq_nonneg (dot (remainder S T ω) P - dot S (selected S P ω))]

end Mixed
end Subthree
