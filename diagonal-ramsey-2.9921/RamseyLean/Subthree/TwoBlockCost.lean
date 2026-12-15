import Subthree.IndependentContraction

/-! Independent blocks need two Gram bounds. Any further independent block costs at most its directional variance. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open Tensor Overlaps Coupling

variable {I J K L W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : V → Vec J}
  {Z : Matrix L K ℝ} {a b c d : ℝ} {e : I × J ≃ K}

lemma moment_cost (hd : 0 ≤ d) (hx : gramMoment μ x 2 ≤ d^2) :
    ‖Quad.momentMatrix μ x‖ ≤ d := by
  apply le_of_sq_le_sq _ hd
  rw [Quad.moment_norm]
  exact hx

lemma independent_le (ha : 0 ≤ a) (hd : 0 ≤ d)
    (h₁ : Op (front Z e) a) (h₂ : Op (front Z (flipKey e)) a)
    (hx : gramMoment μ x 2 ≤ d^2) (hy : gramMoment ν y 2 ≤ d^2) :
    μ.mean (fun i => ν.mean fun j => ‖Z*Tensor.box e (x i) (y j)‖^2) ≤ (a*d)^2 := by
  rw [independent_eq,pow_two]
  apply (inner_le _ _).trans
  rw [route_norm]
  exact mul_le_mul ((h₁ _).trans (mul_le_mul_of_nonneg_left (moment_cost hd hx) ha))
    ((h₂ _).trans (mul_le_mul_of_nonneg_left (moment_cost hd hy) ha))
    (norm_nonneg _) (mul_nonneg ha hd)

lemma variance_le (Z : Matrix L K ℝ) (e : I × J ≃ K) (v : Vec I)
    (h : Residual.Variance ν y b) :
    ν.mean (fun j => ‖Z*Tensor.box e v (y j)‖^2) ≤ b*‖front Z e*v‖^2 := by
  simpa only [fix_action,fix_norm] using h.measure (fixLeft Z e v)

end Slots

end Subthree.Frob
