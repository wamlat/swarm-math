import Subthree.FeatureVector

/-! A common deterministic length bound holds even for vanishing edge factors. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Features
open _root_.Matrix Rates
variable {I J K W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype W] [Fintype V]
  {μ σ ρ τ : Weights W} {ν γ : Weights V}
  {n : ℕ} {B C D : ℝ} {z : W → Vec I} {x : W → Vec J} {y : W → Vec K}

open Residual.Pivot Ent.Normal
variable {π₀ : Weights W} {γ₀ : Bool → Weights V}
  {P : W → W → ℝ} {H : Bool → W → V → ℝ}
  {Q : W → V → ℝ} {ξ a b : ℝ}

def lengthBound (C : ℝ) := √(1+2+(C^2+C^2))

omit [Fintype W] in
lemma view_sq (ν : Weights V) (Q : W → V → ℝ) (v : W) :
    ‖view ν Q v‖^2 = ν.mean (fun y => Q v y ^ 2) := scalar_sq _ _

omit [Fintype W] in
lemma view_le (ν : Weights V) (h : ∀ v y, |Q v y| ≤ C) (v : W) :
    ‖view ν Q v‖^2 ≤ C^2 := by
  rw [view_sq]
  exact ν.mean_le fun y => sq_le_sq.mpr ((h v y).trans (le_abs_self C))

theorem length (π₀ : Weights W) (γ₀ : Bool → Weights V)
    (hp : ∀ i v, P i v ∈ Set.Icc (0:ℝ) 1) (hh : ∀ j v y, |H j v y| ≤ C) (v : W) :
    ‖observe π₀ γ₀ P H v‖ ≤ lengthBound C := by
  apply Real.le_sqrt_of_sq_le
  rw [observe,pair_norm,pair_norm,pair_norm,view_sq,view_sq]
  refine add_le_add (add_le_add (π₀.mean_le fun i => ?_) (π₀.mean_le fun i => ?_))
    (add_le_add (view_le _ (hh true) v) (view_le _ (hh false) v))
  · exact pow_le_one₀ (hp i v).1 (hp i v).2
  exact (xlog_sq _).trans ((add_le_add_right (pow_le_one₀ (hp i v).1 (hp i v).2) _).trans_eq
    (by norm_num))


end Features

end Subthree
