import Subthree.MaskedColumn

/-! The two conditional row laws on a sufficiently large rectangle have explicitly bounded log densities. -/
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

lemma rect_cut (ν : Weights V) (μ : Weights W) (K : V → W → ℝ)
    (A : Finset V) (B : Finset W) :
    rect ν μ K A B = (mass ν A * mass μ B) *
      (cutLaw ν A).mean (fun i => (cutLaw μ B).mean (K i)) := by
  rw [rect_columns,cut_test,mul_assoc]
  rw [Weights.mean_comm]

lemma density_cut (ha : a ≤ mass μ B) (hn : 0 < a) :
    Ent.Density (cutLaw μ B) μ (log a⁻¹) := by
  refine ⟨log_nonneg (one_le_inv₀ hn |>.mpr (ha.trans (mass_le μ B))),?_⟩
  rw [exp_log (inv_pos.mpr hn)]
  exact cut_dominate ha hn

lemma density_pair (ha : a ≤ mass ν A * mass μ B) (hn : 0 < a) :
    Ent.Density (cutLaw ν A) ν (log a⁻¹) ∧ Ent.Density (cutLaw μ B) μ (log a⁻¹) :=
  ⟨density_cut (ha.trans (mul_le_of_le_one_right (mass_nn ν A) (mass_le μ B))) hn,
    density_cut (ha.trans (mul_le_of_le_one_left (mass_nn μ B) (mass_le ν A))) hn⟩


end Averaging

end Subthree
