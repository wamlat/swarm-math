import Subthree.TransferOperator

/-! Control the second moment of the output trace using the fourth Gram moment of the fixed argument. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}

variable {A : K → Matrix J I ℝ}

open Ent.Normal
variable {τ : ℝ}

open Quad (vectorize vectorize_norm)
variable {U : Matrix J J ℝ} {X Y : Matrix I I ℝ}

lemma coord_form (X : Matrix I I ℝ) (v : Vec I) :
    ⟪vectorize X,prodVec v v⟫ = ⟪v,X*v⟫ := by
  rw [prodVec,box_test,real_inner_comm]
  rfl

lemma trace_eval (A : K → Matrix J I ℝ) (v : Vec I) :
    (output A v).trace =
      ⟪vectorize ((table (turn A))ᵀ * table (turn A)),prodVec v v⟫ := by
  rw [coord_form,output,trace_action,← turn_eval,linear_norm,← real_inner_self_eq_norm_sq,
    move_left,← Matrix.mul_assoc]

lemma SplitBounds.trace_moment (h : SplitBounds A n D K₁) (hm : gramMoment μ x 4 ≤ M) :
    μ.mean (fun i => (output A (x i)).trace^2) ≤ (K₁*D)^2*√M*n^2 := by
  let Y := (table (turn A))ᵀ * table (turn A)
  have hh := evaluation_bound μ (liftTwo x) (vectorize Y) 2
  rw [dyad_moment,show 2*2 = 4 by rfl,vectorize_norm] at hh
  have hc : ‖Y‖ ≤ K₁*(n*D) := by
    unfold Y
    rw [← lift_norm (turn A)]
    exact h.turn_bounds.lift_size
  have hp := (gram_nonneg _ _ _).trans hm
  have hg : ‖Y‖^2*√M ≤ (K₁*D)^2*√M*n^2 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hc 2)
      (Real.sqrt_nonneg _)).trans_eq (by ring)
  apply le_trans _ hg
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hp]
  simp only [trace_eval]
  exact hh.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))

end Localize

end Residual

end Subthree.Frob
