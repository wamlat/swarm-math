import Subthree.PivotLift

/-! Multiplication by a uniformly bounded independent column factor preserves the test estimate. -/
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

namespace Pivot
open Retain
variable {H G : Type} [Fintype H] [Fintype G]
  {d q B M ξ ε δ η₁ D : ℝ}
  {X : Matrix K W ℝ} {e : I × J ≃ L}

def paired (e : I × J ≃ L) (x : W → Vec I) (y : W → Vec J) (w : W) :=
  Tensor.box e (x w) (y w)

lemma bounded (ht : Top (analysis μ x) r ε) (e : I × J ≃ L)
    (hb : 0 < B) (hy : ∀ w, ‖y w‖ ≤ B) :
    Top (analysis μ (paired e x y)) r (B^2*ε) := by
  intro K _ D hd hs
  unfold paired
  rw [lift_square]
  exact ht.test hb (lift_op hd hb.le hy)
    ((lift_norm D y hy).trans (mul_le_mul_of_nonneg_left hs (sq_nonneg _)))

omit [Fintype W] [Fintype I] [Fintype J] [Fintype L] in
lemma paired_swap (e : I × J ≃ L) (x : W → Vec I) (y : W → Vec J) :
    paired e x y = paired ((Equiv.prodComm _ _).trans e) y x := by
  funext w
  ext i _
  simp [paired,Tensor.box,Tensor.vec,mul_comm]

lemma bounded_left (ht : Top (analysis μ y) r ε) (e : I × J ≃ L)
    (hb : 0 < B) (hx : ∀ w, ‖x w‖ ≤ B) :
    Top (analysis μ (paired e x y)) r (B^2*ε) := by
  rw [paired_swap]
  intro _ _ D hd hs
  exact bounded ht _ hb hx D hd hs

omit [Fintype I] in
lemma analysis_sub (μ : Weights W) (x x' : W → Vec I) :
    analysis μ (fun w => x w - x' w) = analysis μ x - analysis μ x' := by
  ext
  simp [analysis,rows,mul_sub]


end Pivot

end Residual

end Subthree.Frob
