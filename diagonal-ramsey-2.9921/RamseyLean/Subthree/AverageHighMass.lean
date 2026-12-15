import Subthree.AverageHighColumns

/-! A rectangle with fixed positive excess forces both a substantial row set and a substantial set of high columns. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Averaging
variable {W V : Type} [Fintype W] [Fintype V]
  {μ ρ σ θ : Weights W} {ν : Weights V} {K : V → W → ℝ}
  {M L a b c d p ε D : ℝ} {n k : ℕ} {f g : W → ℝ}

open ES
variable [DecidableEq W] [DecidableEq V] {A : Finset V} {B : Finset W}

lemma substantial {x y z : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ≤ 1) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hm : 0 < M) (he : 0 < ε)
    (h : D*(x*y) + 2*ε ≤ x*((D+ε)*y + M*z)) :
    ε/M ≤ x ∧ ε/M ≤ z := by
  have hu := (mul_le_of_le_one_right hx.1 hy).trans hx.2
  have ht : ε ≤ M*(x*z) := by linarith only [h,mul_le_mul_of_nonneg_left hu he.le]
  rw [div_le_iff₀' hm,div_le_iff₀' hm]
  exact ⟨ht.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hx.1 hz.2) hm.le),
    ht.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hz.1 hx.2) hm.le)⟩

def goodColumns (ν : Weights V) (K : V → W → ℝ) (A : Finset V) (B : Finset W) (d : ℝ) :=
  high B (fun w => (cutLaw ν A).mean (fun i => K i w)) d

omit [DecidableEq W] in
lemma high_mass (hr : Range K M) (hm : 0 < M) (he : 0 < ε) (hd : 0 ≤ D)
    (h : D*(mass ν A*mass μ B) + 2*ε ≤ rect ν μ K A B) :
    ε/M ≤ mass ν A ∧ ε/M ≤ mass μ (goodColumns ν K A B (D+ε)) := by
  apply substantial (D := D) ⟨mass_nn _ _,mass_le _ _⟩ (mass_le μ B)
    ⟨mass_nn _ _,mass_le _ _⟩ hm he
  rw [rect_columns] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (truncate μ B _ (add_nonneg hd he.le) (fun w => (cutLaw ν A).mean_le fun i => (hr i w).2))
    (mass_nn _ _))

end Averaging

end Subthree
