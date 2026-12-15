import Subthree.CubicAdjoint

/-! Regression bounds the retained mass by the fourth moment against the coefficient tensor. -/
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


variable {H : ℝ} {F : Matrix I I ℝ} {G : Matrix J J ℝ}
namespace Middle
open Quad (kron kron_transpose)
variable {A : Matrix (I × J) K ℝ} {R₀ S₀ : Matrix K K ℝ}
  {P' : Matrix I I ℝ} {Q' : Matrix J J ℝ}
  {h κ σ ζ : ℝ} {t : Finset L} {k m : ℕ}

open Quad (flatten vectorize)
variable {U : Matrix (I × J) K ℝ} {v : Vec J} {u : Vec I}

lemma matrix_fourth (X : Matrix I J ℝ) (v : Vec J) :
    ‖X*v‖^4 ≤ fourthSum X * ‖v‖^4 := by
  have hh : ‖X*v‖^2 ≤ ‖Xᵀ*X‖ * ‖v‖^2 := by
    rw [← real_inner_self_eq_norm_sq,move_left,← Matrix.mul_assoc,real_inner_comm]
    apply (inner_le _ _).trans
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (op_of_frob _ v) (norm_nonneg _)
  rw [show 4 = 2*2 by rfl,pow_mul,pow_mul,fourthSum,← mul_pow]
  exact pow_le_pow_left₀ (sq_nonneg _) hh 2

lemma rank_fourth (p : Vec (I × J)) (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) :
    ⟪p,prodVec u v⟫^4 ≤ B^8*fourthSum (flatten p) := by
  rw [prod_test,← Even.pow_abs (by decide : Even 4)]
  apply (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 4).trans
  rw [mul_pow]
  have hb := (norm_nonneg _).trans hu
  apply (mul_le_mul_of_nonneg_right (matrix_fourth _ _) (by positivity : 0 ≤ ‖u‖^4)).trans
  have hh : 0 ≤ fourthSum (flatten p) := sq_nonneg _
  calc
    _ ≤ fourthSum (flatten p)*B^4*B^4 := by gcongr
    _ = _ := by ring

lemma Sample.cycle_signal (h : Sample μ z x y A n D B d) (hf : IsProj F) (hg : IsProj G) :
    (‖kron F G*A‖^2/n)^4 ≤
      B^8*μ.mean (fun i => ⟪cycle (kron F G*A)*z i,cube (z i)⟫) := by
  rw [h.fit.test (pair_proj hf hg),mul_div_cancel_left₀ _ h.pos.ne']
  apply (mean_fourth μ _).trans
  rw [← Weights.mean_scale]
  apply μ.mean_mono
  intro i
  rw [cycle_test,Matrix.mul_assoc]
  exact rank_fourth _ (h.first i) (h.last i)


end Middle

end Localize

end Residual

end Subthree.Frob
