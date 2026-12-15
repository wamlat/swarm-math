import Subthree.CompareEntropy

/-! Variational inequalities for a single coordinate of the entropy comparison. -/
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

def optimizer (a b t : ℝ) := a/((1-t)*a+t*b)

lemma optimum (a b t : ℝ) :
    fraction a b t = 2*a*optimizer a b t - ((1-t)*a+t*b)*optimizer a b t^2 := by
  unfold fraction optimizer
  by_cases h : (1-t)*a+t*b = 0
  · simp [h]
  generalize (1-t)*a+t*b = y at *
  field_simp
  ring

lemma diagonal_fraction (a t : ℝ) :
    fraction (a^2) ((a^2)^2) t = a^2/((1-t)+t*a^2) := by
  unfold fraction
  by_cases ha : a = 0
  · simp [ha]
  rw [show (1-t)*a^2+t*(a^2)^2 = a^2*((1-t)+t*a^2) by ring,
    sq (a^2),mul_div_mul_left _ _ (pow_ne_zero _ ha)]

lemma scalar_upper (a b : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    2*(a*b) - (1-t)*b^2 - t*(a*b)^2 ≤ fraction (a^2) ((a^2)^2) t := by
  have hp : 0 < (1-t)+t*a^2 := add_pos_of_pos_of_nonneg (sub_pos.mpr ht.2)
    (mul_nonneg ht.1.le (sq_nonneg _))
  rw [diagonal_fraction a t,le_div_iff₀ hp]
  nlinarith only [sq_nonneg (a-((1-t)+t*a^2)*b)]

lemma zero_upper (a b : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    2*(0*b) - (1-t)*b^2 - t*(a*b)^2 ≤ 0 := by
  have h₁ := mul_nonneg (sub_nonneg.mpr ht.2.le) (sq_nonneg b)
  have h₂ := mul_nonneg ht.1.le (sq_nonneg (a*b))
  linarith only [h₁,h₂]


end Coupling

end Subthree.Frob
