import Subthree.CappedRecovery

/-! Positivity, order, and trace comparison for the matrix maps. -/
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

lemma transfer_positive (A : K → Matrix J I ℝ) (hp : X.PosSemidef) :
    (transfer A X).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro k _
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hp.mul_mul_conjTranspose_same (A k)

lemma transfer_mono (A : K → Matrix J I ℝ) (hp : (Y-X).PosSemidef) :
    (transfer A Y-transfer A X).PosSemidef := by
  have hh := transfer_positive A hp
  simpa only [transfer,Matrix.mul_sub,Matrix.sub_mul,sum_sub_distrib] using hh

lemma positive_dual (hp : X.PosSemidef) (ho : Op Y b) :
    ⟪X,Y⟫ ≤ b*X.trace := by
  obtain ⟨s⟩ := positive_root hp
  rw [← s.gram,move_right,real_inner_comm,gram_columns,sq,← mul_assoc]
  apply (inner_le _ _).trans
  rw [s.symm]
  exact mul_le_mul_of_nonneg_right (ho s.S) (norm_nonneg _)

lemma transfer_trace (A : K → Matrix J I ℝ) (hp : X.PosSemidef)
    (ho : Op (sumGram (fun k => (A k)ᵀ)) b) :
    (transfer A X).trace ≤ b*X.trace := by
  classical
  have hh : pull A 1 = sumGram (fun k => (A k)ᵀ) := by
    simp only [pull,transfer,Matrix.mul_one,sumGram]
  have he := transfer_pair A X 1
  rw [hh,real_inner_comm,inner_trace,Matrix.transpose_one,Matrix.one_mul] at he
  rw [he]
  exact positive_dual hp ho

end Localize

end Residual

end Subthree.Frob
