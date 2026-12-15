import Subthree.ConfinedTensor

/-! Identify the transfer pairing exactly with the squared norm of the projected tensor. -/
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

variable {F : Matrix I I ℝ} {G : Matrix J J ℝ}

lemma pair_sq (hp : IsProj P) (hq : IsProj Q) (A : Matrix J I ℝ) :
    ⟪A*P*Aᵀ,Q⟫ = ‖Q*(A*P)‖^2 := by
  have he : A*P*(A*P)ᵀ = A*P*Aᵀ := by
    rw [Matrix.transpose_mul,hp.symm,← Matrix.mul_assoc,Matrix.mul_assoc A,hp.square]
  rw [← he,move_right,Matrix.transpose_transpose,← real_inner_self_eq_norm_sq,
    move_left Q,← Matrix.mul_assoc Qᵀ,hq.gram]

lemma pair_third (hp : IsProj P) (hq : IsProj Q)
    (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J) (z : W → Vec K) :
    ⟪transfer (family μ n x y z) P,Q⟫ =
      n^2 * triple μ z (projectRows Q y) (projectRows P x) := by
  rw [← form_norm,← Matrix.frobenius_norm_transpose,← family_table,table_norm,transfer,sum_inner]
  apply sum_congr rfl
  intro k _
  rw [family_image hp,pair_sq hp hq]

lemma restore (hn : 0 < n) (hp : IsProj P) (hq : IsProj Q)
    {H : Matrix K K ℝ} (hh : IsProj H)
    (hs : n*ξ < ⟪transfer (family μ n x y (projectRows H z)) P,Q⟫) :
    ξ < n*triple μ z (projectRows Q y) (projectRows P x) := by
  apply lt_of_mul_lt_mul_left _ hn.le
  rw [← mul_assoc,← sq,← form_norm]
  rw [pair_third hp hq,← form_norm,form_left] at hs
  exact hs.trans_le (pow_le_pow_left₀ (norm_nonneg _) ((hh.bound _).trans_eq (one_mul _)) 2)


end Localize

end Residual

end Subthree.Frob
