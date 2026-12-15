import Subthree.GrowthLocalBump

/-! Normalizing the columns pays at most twice the absolute action divided by the number of rounds. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Growth
variable {W V Z : Type} [Fintype W] [Fintype V] [Fintype Z]
  {μ σ : Weights W} {ν : Weights V}
  {f : W → ℝ} {g J : V → ℝ} {X L : W → V → ℝ} {label : V → Z}
  {u δ c h P a b K t n : ℝ}

open Frob.Residual Frob.Residual.Pivot Rates

lemma near_range {z : ℝ} (hk : 2 ≤ K) (hz : K * |z-1| ≤ 1) :
    z ∈ Set.Icc (1/2:ℝ) 2 := by
  have h := (mul_le_mul_of_nonneg_right hk (abs_nonneg _)).trans hz
  exact ⟨by linarith only [h,neg_le_abs (z-1)],by linarith only [h,le_abs_self (z-1)]⟩

lemma near_div {z : ℝ} (hz : 1/2 ≤ z) (t : ℝ) : |t/z| ≤ 2 * |t| := by
  have hp : 0 < z := by linarith
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_right hz (abs_nonneg t)]

lemma normalize_lower {z : ℝ} (hk : 2 ≤ K) (hz : K * |z-1| ≤ 1) (t : ℝ) :
    t - 2/K * |t| ≤ t/z := by
  have hp : 0 < K := by linarith
  have he := (near_range hk hz).1
  have h : 0 < z := by linarith
  have h₁ : |z-1| ≤ 1/K := (le_div_iff₀ hp).mpr (by rwa [mul_comm])
  rw [sub_le_comm,show t - t/z = (z-1)*(t/z) by field_simp]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact (mul_le_mul h₁ (near_div he t) (abs_nonneg _) (by positivity)).trans_eq (by ring)

lemma normalized_bump {m : ℕ} {z : ℝ} (hm : 16 ≤ (m:ℝ)) (hk : 2 ≤ K)
    (hz : K * |z-1| ≤ 1) (ht : eps m * |t| ≤ 1) :
    exp (t - 2/K * |t| - 8) ≤ bump m (t/z) := by
  have hp : 0 < m := Nat.cast_pos.mp (by linarith : 0 < (m:ℝ))
  apply (exp_le_exp.mpr (sub_le_sub (normalize_lower hk hz t) le_rfl)).trans
  apply local_bump hm
  apply eps_sqr hp
  apply (mul_le_mul_of_nonneg_left (near_div (near_range hk hz).1 t) (eps_pos hp).le).trans
  linarith only [ht]


end Growth

end Subthree
