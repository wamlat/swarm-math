import Subthree.Operators
import Subthree.Ratio

/-! The O(1) operator estimate in (4.1) with explicit constants. -/
noncomputable section
namespace Subthree.Variation
open Overlaps Real Finset Tails
open Overlaps.Cert (Arm)
variable {V : Type} [Fintype V] {p r ξ D u δ : ℝ} {n : ℕ}
  {A : Arm V p r} {μ : Weights V} {c : V → ℝ}

lemma cs (ν : Weights V) (f g : V → ℝ) :
    (ν.mean fun i => f i*g i)^2 ≤
      (ν.mean fun i => (f i)^2)*(ν.mean fun i => (g i)^2) := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun i _ => mul_nonneg (ν.nonneg i) (sq_nonneg _)
  · exact fun i _ => mul_nonneg (ν.nonneg i) (sq_nonneg _)
  · intro i _; exact le_of_eq (by ring)

lemma centre (ν : Weights V) (f : V → ℝ) :
    ν.mean (fun i => (f i-ν.mean f)^2) ≤ ν.mean (fun i => (f i)^2) := by
  simp only [sub_sq,Weights.mean_add,Weights.mean_sub,Weights.mean_right,
    Weights.mean_scale,Weights.mean_const]
  linarith only [sq_nonneg (ν.mean f)]

lemma centre_action (f : V → ℝ) :
    applyL A n (fun i => f i - A.ν.mean f) = applyL A n f := by
  funext i
  unfold applyL
  simp only [mul_sub,Weights.mean_sub,Weights.mean_right,Matrix.centred,zero_mul,sub_zero]

variable (st : A.Stationary μ c n ξ D) (hn : 1 < n) (hD : 0 < D)
  (hx : 0 < ξ) (he : r*(1+ξ) = n)
include st hn hD hx he

lemma mean_action (f : V → ℝ) : μ.mean (applyL A n f) =
    A.ν.mean (fun i => drift A.ν (A.ν.escort (1+ξ)) n i * f i) := by
  unfold applyL
  rw [μ.mean_comm A.ν (fun i y => Matrix.L A n i y * f y)]
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [Weights.mean_right,← mul_assoc, column_identity st hn hD hx he,← mul_assoc]
  have e := ratio_mul A.ν hx i
  unfold drift
  rw [mul_left_comm (A.ν.mass i) (n:ℝ),mul_sub (A.ν.mass i),e,mul_one]

variable [DecidableEq V] {S : Finset V}

def opCost (u δ β : ℝ) := 1088*(u/b u δ)^2 + 4*u*(1+1/β)

set_option maxHeartbeats 800000 in
theorem op_bound (h : Control (A.ν.escort (1+ξ)) S u δ)
    (hu : r*ξ = u) (hl : 2*(u/n) ≤ b u δ) (g : V → ℝ) :
    μ.mean (fun i => (applyL A n g i)^2) ≤ opCost u δ A.β * A.ν.mean (fun y => (g y)^2) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have he' : (u/n)*(1+ξ) = ξ := by
    rw [div_mul_eq_mul_div,div_eq_iff hp.ne',← hu,← he];ring
  have hu' : 0 < u := h.pos
  have hhalf : 2*(u/n) ≤ 1 := hl.trans (by
    apply le_of_mul_le_mul_right _ hu'
    linarith only [h.be,h.small,hu'])
  have hξ : 1+ξ ≤ 2 := by
    have := mul_le_mul_of_nonneg_right hhalf (by positivity : 0 ≤ 1+ξ)
    linarith only [this,he']
  have hβ := A.bp
  let T := A.ν.mean (fun i => (g i)^2)
  have hT : 0 ≤ T := A.ν.mean_nonneg fun _ => sq_nonneg _
  have hav : (μ.mean (applyL A n g))^2 ≤ 1088*(u/b u δ)^2 * T := by
    rw [mean_action st hn hD hx he]
    exact (cs _ _ _).trans (mul_le_mul_of_nonneg_right
      (rescaled hx h (Nat.zero_lt_of_lt hn) he' hl) hT)
  let f := fun y => g y - A.ν.mean g
  have hf : A.ν.mean f = 0 := by unfold f;rw [Weights.mean_sub,Weights.mean_const,sub_self]
  have hvar : variance (A.ν.escort (1+ξ)) f ≤ (1+1/A.β)*T := by
    apply (sub_le_self _ (sq_nonneg _)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (centre A.ν g) (by positivity))
    rw [← Weights.mean_scale]
    apply sum_le_sum
    intro i _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (density_ratio st hn hD hx he i) (sq_nonneg (f i))
  have hv := operator st hn hD hx he f hf
  unfold f at hv hvar
  rw [centre_action,hu] at hv
  have hv' : (1-1/(n:ℝ)) * variance μ (applyL A n g) ≤ 2*u*((1+1/A.β)*T) := by
    apply hv.trans
    apply (mul_le_mul_of_nonneg_left hvar (by positivity : 0 ≤ u*(1+ξ))).trans
    exact mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left hξ hu'.le])
      (by positivity)
  have hlow : 1/2 ≤ 1-1/(n:ℝ) := by field_simp; linarith
  have hx' : variance μ (applyL A n g) ≤ 4*u*(1+1/A.β)*T := by
    rcases le_total (variance μ (applyL A n g)) 0 with h₁|h₁
    · exact h₁.trans (by positivity)
    linarith only [hv',mul_le_mul_of_nonneg_right hlow h₁]
  unfold variance at hx'
  unfold opCost
  change _ ≤ _ * T
  linarith only [hx',hav]

end Subthree.Variation
