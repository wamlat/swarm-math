import Subthree.MaskedWeightedFactor

/-! The sign estimate is uniform over all row multipliers between zero and one, without conditioning on their support. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Weighted
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {n r u δ c : ℝ}

open Ent
variable {σ ρ : Weights W} {a b l : ℝ} {T : Finset V}

lemma Input.weighted_sign (h : Input μ ν L n r u δ c)
    (ds : Density σ μ a) (dr : Density ρ μ b)
    (hl : 0 ≤ l) (hL : ∀ i y, |L i y| ≤ exp l) (T : Finset V)
    {f : W → ℝ} (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) :
    -(Ent.err u δ c a b l / n) ≤ σ.mean (fun i => ρ.mean (Weighted.masked ν L r T i) * f i) := by
  classical
  let m := fun y => if y ∈ T then (1:ℝ) else 0
  have hm (y : V) : m y ∈ Set.Icc (0:ℝ) 1 := by unfold m; split <;> simp
  have hh (i : W) : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hx := Ent.mask (h.tests.upper ds hf) (h.tests.upper dr hh) hl
    (adj_bound σ hf hL) (adj_bound ρ hh hL) hm
  simp only [adj_one] at hx
  have he : 0 ≤ Ent.err u δ c a b l := (abs_nonneg _).trans hx
  have hg : 0 ≤ ν.mean (fun y => m y*(max (-adjoint σ L f y) 0 * max (-D ρ L y) 0)) := by
    apply Weights.mean_nonneg
    intro y
    exact mul_nonneg (hm y).1 (mul_nonneg (le_max_right _ _) (le_max_right _ _))
  rw [weighted_factor]
  apply (neg_le_neg (div_le_div_of_nonneg_left he h.power h.low)).trans
  rw [← neg_div]
  apply div_le_div_of_nonneg_right _ (h.power.le.trans h.low)
  exact (abs_le.mp hx).1.trans (sub_le_self _ hg)

end Weighted

end Subthree
