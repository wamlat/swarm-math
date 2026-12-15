import Subthree.WeightedDisplacement

/-! Bounds needed for the weighted mean of a positive displacement. -/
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

lemma bounded_weighted_displacement {w Y : W → V → ℝ} {M : ℝ}
    (hn : 0 < n) (hy : ∀ i j, 0 ≤ Y i j) (hm : 0 < M)
    (hw : μ.mean (fun i => ν.mean fun j => w i j ^ 4) ≤ a)
    (hs : μ.mean (fun i => ν.mean fun j => Y i j ^ 2) ≤ b*n^2)
    (hl : a+b ≤ M) (hd : M*μ.mean (fun i => ν.mean (Y i)) ≤ n) :
    μ.mean (fun i => ν.mean fun j => w i j*Y i j) ≤ 2*n := by
  apply (weighted_displacement hn hy hm μ ν).trans
  rw [two_mul]
  apply add_le_add hd
  rw [div_le_iff₀ hm]
  apply (add_le_add (mul_le_mul_of_nonneg_left hw hn.le)
    (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hn.le))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hl hn.le)
  exact le_of_eq (by field_simp)

lemma square_sum_three {w p q z : ℝ} (hw : 0 ≤ w) (he : w ≤ p+q+z) :
    w^2 ≤ 3*(p^2+q^2+z^2) := by
  apply (pow_le_pow_left₀ hw he _).trans
  nlinarith only [sq_nonneg (p-q),sq_nonneg (p-z),sq_nonneg (q-z)]

lemma trace_square {Y : W → V → ℝ} {b : ℝ}
    (h : nuclear (encode μ ν Y) ≤ b) :
    μ.mean (fun i => ν.mean fun j => Y i j ^ 2) ≤ b^2 := by
  have he := pow_le_pow_left₀ (norm_nonneg _) ((norm_le_nuclear _).trans h) 2
  rw [encode_norm] at he
  exact he

end Residual

end Subthree.Frob
