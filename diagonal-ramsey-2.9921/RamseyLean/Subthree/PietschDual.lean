import Subthree.PietschSign

/-! Duality turns the scalar cube bound into a mean length bound for all Frobenius contractions. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Pietsch
open _root_.Matrix
variable {I V W : Type} [Fintype I] [Fintype V] [Fintype W]
  {ν : Weights V} {μ σ : Weights W} {L : W → V → ℝ}
  {K B C D R t : ℝ} {z : V → Vec I} {x u : Vec I} {Z : Matrix I I ℝ}

open Coins Signs

def Cube (ν : Weights V) (z : V → Vec I) (B : ℝ) :=
  ∀ f : V → ℝ, (∀ y, |f y| ≤ 1) → ‖Tensor.moment ν z f‖ ≤ B

lemma Cube.dual (hc : Cube ν z B) (x : Vec I) :
    ν.mean (fun y => |⟪x,z y⟫|) ≤ ‖x‖*B := by
  let f := fun y => Observe.signOf ⟪x,z y⟫
  have hf (y) : |f y| ≤ 1 := by unfold f Observe.signOf; split <;> norm_num
  have h := (Frob.inner_le x _).trans (mul_le_mul_of_nonneg_left (hc f hf) (norm_nonneg _))
  simpa only [Tensor.moment_test, f, Observe.sign_abs] using h

lemma projected [DecidableEq I] (Z : Matrix I I ℝ) :
    (law fair I).mean (fun b => ‖Zᵀ * bit b‖) ≤ ‖Z‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  apply (Mixed.sq_mean _ _).trans_eq
  have e (b : I → Bool) (i : I) :
      (Zᵀ * bit b) i () = scalar (fun j => Z j i) b := rfl
  simp only [Tensor.squares,e,Labels.mean_fin,scalar_sq,lengthSq]
  rw [norm_square]
  exact sum_comm

theorem Cube.lift (hc : Cube ν z B) (hb : 0 ≤ B) (hz : ‖Z‖ ≤ 1) :
    ν.mean (fun y => ‖Z*z y‖) ≤ B*loss := by
  classical
  apply (ν.mean_mono (fun y => sign_lower (Z*z y))).trans
  rw [ν.mean_right,ν.mean_comm (law fair I) (fun y b => |⟪bit b,Z*z y⟫|)]
  apply mul_le_mul_of_nonneg_right _ loss_pos.le
  have h (b : I → Bool) := hc.dual (Zᵀ * bit b)
  simp only [move_left,Matrix.transpose_transpose] at h
  apply ((law fair I).mean_mono h).trans
  rw [Weights.mean_right]
  exact mul_le_of_le_one_left hb ((projected Z).trans hz)


end Pietsch

end Subthree
