import Subthree.SixthBound

/-! An upper cutoff of a positive Gram matrix has squared error controlled by its third trace moment. -/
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

lemma cube_gram (R : Matrix J K ℝ) :
    ‖(R*Rᵀ)*R‖^2 = ⟪(R*Rᵀ)*(R*Rᵀ),R*Rᵀ⟫ := by
  rw [← real_inner_self_eq_norm_sq,move_right,Matrix.mul_assoc (R*Rᵀ) R Rᵀ,real_inner_comm]

structure Capped (U Q : Matrix J J ℝ) (τ : ℝ) : Prop where
  pos : U.PosSemidef
  below : (Q-U).PosSemidef
  bound : Op U τ

theorem cap_gram (R : Matrix J K ℝ) (ht : 0 < τ) :
    ∃ U, Capped U (R*Rᵀ) τ ∧ τ*‖R*Rᵀ-U‖^2 ≤ ‖(R*Rᵀ)*R‖^2 := by
  classical
  obtain ⟨e⟩ := spectrum R (show (0:ℝ) ≤ 1 by norm_num)
  let f (i : J) := if e.d i ≤ τ then e.d i else 0
  have hf (i : J) : 0 ≤ f i ∧ f i ≤ e.d i ∧ f i ≤ τ := by
    unfold f
    split
    · exact ⟨e.dn i,le_rfl,by assumption⟩
    exact ⟨le_rfl,e.dn i,ht.le⟩
  have he := e.row
  rw [one_smul] at he
  rw [cube_gram,← he]
  refine ⟨e.p.mat f,⟨axes_positive _ fun i => (hf i).1,?_,
    e.p.operator ht.le fun i => (abs_of_nonneg (hf i).1).le.trans (hf i).2.2⟩,?_⟩
  · rw [← e.p.sub]
    exact axes_positive _ fun i => sub_nonneg.mpr (hf i).2.1
  rw [← e.p.sub,e.p.norm_sq,← e.p.mul,axes_pair,mul_sum]
  apply sum_le_sum
  intro i _
  unfold f
  split
  · rw [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
    exact mul_nonneg (mul_self_nonneg _) (e.dn i)
  · next h =>
      rw [sub_zero,mul_comm τ,sq]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge h) (mul_self_nonneg _)

end Localize

end Residual

end Subthree.Frob
