import Subthree.ScalarTailCost

/-! Average the scalar restriction inequality over the signs, recovering the full vector norm. -/
noncomputable section
namespace Subthree.Signs
open Overlaps Real Finset Ent Coins Filter
open scoped Topology
variable {I W V : Type} [Fintype I] [DecidableEq I] [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {A B C p t : ℝ}

open Weighted
variable {f : V → ℝ} {k : W → ℝ} {D : V → I → ℝ}

theorem vector_restricted (h : Fourth μ ν L C) (hp : 0 ≤ p) (hop : Op μ ν L p)
    (ht : 0 < t) (hk : ∀ i, k i = 0 ∨ k i = 1) (hd : ∀ y, lengthSq (D y) ≤ B) :
    μ.mean (fun i => k i * lengthSq (imageRow ν L D i)) ≤
      2*t^2 * √(μ.mean k * C) + 2*(p*((t^2)⁻¹ * fourthCost B)) := by
  let ρ := law fair I
  have hu := ρ.mean_mono fun z => scalar_restricted h hp hop ht hk (fun y => scalar (D y) z)
  simp only [scalar_action,Weights.mean_add,Weights.mean_const,Weights.mean_scale] at hu
  rw [ρ.mean_comm μ (fun z i => k i * scalar (imageRow ν L D i) z ^ 2),
    ρ.mean_comm ν (fun z y => scalar (D y) z ^ 4)] at hu
  simp only [Weights.mean_scale,ρ,scalar_sq] at hu
  apply hu.trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (ν.mean_le fun y => scalar_fourth (D y) (hd y))
      (by positivity)) hp) (by norm_num))

theorem upgrade (h : Fourth μ ν L C) (hc : 0 ≤ C) (hp : 0 ≤ p) (hop : Op μ ν L p)
    (ht : 0 < t) (hd : ∀ y, lengthSq (D y) ≤ B) {u : W → ℝ} (hn : ∀ i, 0 ≤ u i)
    (hu : ∀ i, u i ^ 2 ≤ lengthSq (imageRow ν L D i)) :
    μ.mean (fun i => u i^2) ≤ μ.mean u +
      (2*t^2 * √(μ.mean u * C) + 2*(p*((t^2)⁻¹ * fourthCost B))) := by
  let w (i : W) := if 1 ≤ u i then (1:ℝ) else 0
  have hw (i) : w i = 0 ∨ w i = 1 := by unfold w; split <;> simp
  have hm : μ.mean w ≤ μ.mean u := μ.mean_mono fun i => by unfold w; split; assumption; exact hn i
  have he (i : W) : u i^2 ≤ u i + w i * lengthSq (imageRow ν L D i) := by
    unfold w
    split
    · rw [one_mul]; exact (hu i).trans (le_add_of_nonneg_left (hn i))
    rename_i hi
    rw [zero_mul,add_zero,pow_two]
    exact mul_le_of_le_one_right (hn i) (le_of_not_ge hi)
  refine (μ.mean_mono he).trans ?_
  rw [Weights.mean_add]
  apply add_le_add le_rfl
  apply (vector_restricted h hp hop ht hw hd).trans
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right hm hc)) (by positivity)) le_rfl

end Subthree.Signs
