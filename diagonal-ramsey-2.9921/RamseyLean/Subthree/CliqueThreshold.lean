import Subthree.CliqueFirstDraw

/-! A positive fraction of good first vertices and the atom bound after conditioning on one neighborhood. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace ES
variable {V : Type} [Fintype V] [DecidableEq V]
  {C : Colour V} {W Q S Y Z : Finset V} {μ : Weights V}
  {N k : ℕ} {j : Bool} {p a b c d t δ ε : ℝ}

open Frob Observe
open scoped Classical
variable {σ ρ : Weights V} {v : Fin k → V}

lemma half_mean (hw : mass μ W ≤ 1/2) {f : V → ℝ} (hn : ∀ x, 0 ≤ f x)
    (hg : ∀ x, x ∉ W → a ≤ f x) (ha : 0 ≤ a) : a/2 ≤ μ.mean f := by
  have he (x : V) : a - (if x ∈ W then 1 else 0)*a ≤ f x := by
    by_cases h : x ∈ W
    · simpa [h] using hn x
    · simpa [h] using hg x h
  apply le_trans _ (μ.mean_mono he)
  rw [Weights.mean_sub,Weights.mean_const,Weights.mean_right,← mass_mean]
  linarith only [mul_le_mul_of_nonneg_right hw ha]

def lower (d : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => (d^k * lower d k) / 2

lemma lower_pos (hd : 0 < d) (k : ℕ) : 0 < lower d k := by
  induction k with
  | zero => exact one_pos
  | succ k ih => rw [lower]; positivity

lemma neighbor_atom {x : V} (hd : 0 < d) 
    (hg : d ≤ degree C j μ x) (hμ : ∀ y, μ.mass y ≤ d*a)
    (h : Ent.DensityLaw μ σ (fun y => edge C j y x)) (y : V) :
    σ.mass y ≤ a := by
  apply le_of_mul_le_mul_right _ hd
  have he : μ.mass y * edge C j y x = σ.mass y * degree C j μ x := h.masses y
  rw [mul_comm a]
  exact (mul_le_mul_of_nonneg_left hg (σ.nonneg y)).trans (he.symm.le.trans
    ((mul_le_of_le_one_right (μ.nonneg y) (edge_mem _ _ _ _).2).trans (hμ y)))

end ES

end Subthree
