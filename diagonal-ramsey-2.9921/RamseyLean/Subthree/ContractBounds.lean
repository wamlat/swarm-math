import Subthree.ContractSupport

/-! Bound a contraction's trace using the variance in the inserted direction. -/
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

lemma left_op (ho : Op U M) (hm : 0 ≤ M) (v : Vec J) : Op (left U v) (M*‖v‖) := by
  apply op_of_cols (by positivity)
  intro u
  rw [left_apply]
  apply (Op.transpose ho hm _).trans_eq
  rw [prodVec,box_norm]
  ring

lemma right_op (ho : Op U M) (hm : 0 ≤ M) (u : Vec I) : Op (right U u) (M*‖u‖) := by
  apply op_of_cols (by positivity)
  intro v
  rw [right_apply]
  apply (Op.transpose ho hm _).trans_eq
  rw [prodVec,box_norm,mul_assoc]

lemma contract_variance (hv : Variance μ y (D/n)) (hn : 0 < n) (hD : 0 ≤ D)
    (hg : IsProj G) (v : Vec J) (w : W → Vec L) (hw : ∀ i, ‖w i‖ ≤ B) :
    n*μ.mean (fun i => ‖⟪v,G*y i⟫ • w i‖^2) ≤ D*B^2*‖v‖^2 := by
  have hu : μ.mean (fun i => ‖⟪v,G*y i⟫ • w i‖^2) ≤
      μ.mean (fun i => B^2*⟪y i,G*v⟫^2) := by
    apply μ.mean_mono
    intro i
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_comm,move_left,hg.symm,
      mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hw i) 2) (sq_nonneg _)
  rw [Weights.mean_scale] at hu
  apply (mul_le_mul_of_nonneg_left hu hn.le).trans
  have he := (hv (G*v)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (proj_left hg v) 2) (by positivity))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (sq_nonneg B)) hn.le).trans_eq
    (by field_simp)


end Middle

end Localize

end Residual

end Subthree.Frob
