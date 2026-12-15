import Subthree.BlockContraction

/-! Put the two matrix flattenings in the same coordinate order before taking their inner product. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open Tensor Overlaps Coupling

variable {I J K L W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : V → Vec J}
  {Z : Matrix L K ℝ} {a b c d : ℝ} {e : I × J ≃ K}

def route (Y : Matrix (L × I) J ℝ) : Matrix (L × J) I ℝ :=
  Matrix.of fun lj i => Y (lj.1,i) lj.2

lemma route_norm (Y : Matrix (L × I) J ℝ) : ‖route Y‖ = ‖Y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_square,norm_square,
    Fintype.sum_prod_type,Fintype.sum_prod_type]
  exact sum_congr rfl fun l _ => sum_comm

lemma route_inner (X : Matrix (L × J) I ℝ) (Y : Matrix (L × I) J ℝ) :
    ⟪X,route Y⟫ = ⟪route X,Y⟫ := by
  rw [inner_entries,inner_entries,Fintype.sum_prod_type,Fintype.sum_prod_type]
  exact sum_congr rfl fun l _ => sum_comm

lemma route_dyad (X : Matrix (L × J) I ℝ) (Y : Matrix (L × I) J ℝ) (v : Vec I) (u : Vec J) :
    ⟪X*(v*vᵀ),route (Y*(u*uᵀ))⟫ =
      ∑ l, (∑ j, (X*v) (l,j) () * u j ()) * (∑ i, (Y*u) (l,i) () * v i ()) := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,inner_entries,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro l _
  rw [sum_mul]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [route,Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_unique]
  ring

end Slots

end Subthree.Frob
