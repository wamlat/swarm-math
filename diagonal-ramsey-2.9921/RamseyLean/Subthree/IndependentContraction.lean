import Subthree.RoutedPairing

/-! Two independent contractions put one second moment on each side of a single inner product. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open Tensor Overlaps Coupling

variable {I J K L W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : V → Vec J}
  {Z : Matrix L K ℝ} {a b c d : ℝ} {e : I × J ≃ K}

lemma contract_dyad (Z : Matrix L K ℝ) (e : I × J ≃ K) (v : Vec I) (u : Vec J) :
    ‖Z*Tensor.box e v u‖^2 =
      ⟪front Z e*(v*vᵀ),route (front Z (flipKey e)*(u*uᵀ))⟫ := by
  rw [route_dyad,← real_inner_self_eq_norm_sq]
  calc
    _ = ⟪fixLeft Z e v*u,fixLeft Z (flipKey e) u*v⟫ := by rw [fix_action,fix_action']
    _ = _ := by
      rw [entries]
      apply sum_congr rfl
      intro l _
      rw [Matrix.mul_apply,Matrix.mul_apply]
      rfl

lemma mean_dyad (μ : Weights W) (x : W → Vec I) (X Y : Matrix L I ℝ) :
    μ.mean (fun i => ⟪X*(x i*(x i)ᵀ),Y⟫) = ⟪X*Quad.momentMatrix μ x,Y⟫ := by
  simp only [Quad.momentMatrix,Quad.cov,one_smul,Matrix.mul_sum,Matrix.mul_smul,
    sum_inner,real_inner_smul_left,Weights.mean]

lemma mean_dyad' (μ : Weights W) (x : W → Vec I) (X Y : Matrix L I ℝ) :
    μ.mean (fun i => ⟪Y,X*(x i*(x i)ᵀ)⟫) = ⟪Y,X*Quad.momentMatrix μ x⟫ := by
  simp only [Quad.momentMatrix,Quad.cov,one_smul,Matrix.mul_sum,Matrix.mul_smul,
    inner_sum,real_inner_smul_right,Weights.mean]

lemma independent_eq (Z : Matrix L K ℝ) (e : I × J ≃ K)
    (μ : Weights W) (ν : Weights V) (x : W → Vec I) (y : V → Vec J) :
    μ.mean (fun i => ν.mean fun j => ‖Z*Tensor.box e (x i) (y j)‖^2) =
    ⟪front Z e*Quad.momentMatrix μ x,route (front Z (flipKey e)*Quad.momentMatrix ν y)⟫ := by
  simp only [contract_dyad,route_inner,mean_dyad']
  simp only [← route_inner,mean_dyad]

end Slots

end Subthree.Frob
