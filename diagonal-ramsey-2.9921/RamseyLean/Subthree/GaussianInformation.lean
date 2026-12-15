import Subthree.GaussianExpansion

/-! A dimension and second-moment bound for the mutual information at every positive bandwidth. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Coupling
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {a b c d t s ℓ r : ℝ}
  {p q : I → ℝ} {f g : J → ℝ}
  {M R S X Y Z : Matrix W W ℝ} {u v : Vec W}

variable {x : W → Vec I} {y : W → Vec J} {z : W → Vec K}

lemma feature_pay (μ : Weights W) (x : W → Vec I) (hl : 0 < ℓ)
    (hr : 0 < r) (hs : r < 1) (i : W) :
    HasSum (fun k => feature μ x ℓ k i^2*(-log (geometric r k)))
      (μ.mass i*(Fintype.card I*(-log (1-r)) + ‖x i‖^2/ℓ*(-log r))) := by
  let y := (√ℓ)⁻¹ • x i
  have he := (((coherent_total y).mul_right (Fintype.card I*(-log (1-r)))).add
    ((coherent_mean y).mul_right (-log r))).mul_left (μ.mass i)
  dsimp only [y] at he
  rw [scale_norm hl,one_mul] at he
  convert he using 1
  funext k
  rw [feature,mul_pow,Real.sq_sqrt (μ.nonneg i),geometric_cost hr hs]
  ring

def fee (D N ℓ r : ℝ) := D*(-log (1-r)) + N/ℓ*(-log r)+1

theorem information_bound (z : PositiveRoot (gauss μ x ℓ)) (hl : 0 < ℓ)
    (hr : 0 < r) (hs : r < 1) :
    information μ z.S ≤ fee (Fintype.card I) (μ.mean fun i => ‖x i‖^2) ℓ r := by
  have he := root_information (gauss_expansion μ x hl) z (gauss_diag μ x ℓ)
    (geometric_pos hr hs) (geometric_total hr.le hs I) (feature_pay μ x hl hr hs)
  apply he.trans_eq
  unfold fee Weights.mean
  simp only [mul_add,sum_add_distrib,← sum_mul,μ.total,one_mul,
    ← mul_assoc,← mul_div_assoc,← sum_div]


end Coupling

end Subthree.Frob
