import Subthree.CoherentColumns

/-! A product of geometric laws charges an affine function of the total count. -/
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

def geometric (r : ℝ) (k : I → ℕ) := ∏ i, ((1-r)*r^(k i))

lemma geometric_pos (hr : 0 < r) (hs : r < 1) (k : I → ℕ) :
    0 < geometric r k :=
  prod_pos fun _ _ => mul_pos (sub_pos.mpr hs) (pow_pos hr _)

lemma geometric_total (hr : 0 ≤ r) (hs : r < 1) (I : Type) [Fintype I] :
    HasSum (geometric (I := I) r) 1 := by
  have he : HasSum (fun m : ℕ => (1-r)*r^m) 1 := by
    simpa only [mul_inv_cancel₀ (sub_pos.mpr hs).ne'] using
      (hasSum_geometric_of_lt_one hr hs).mul_left (1-r)
  unfold geometric
  simpa only [prod_const_one] using product_series (fun _ : I => fun m => (1-r)*r^m)
    (fun _ => 1) (fun _ => he)

lemma geometric_cost (hr : 0 < r) (hs : r < 1) (k : I → ℕ) :
    -log (geometric r k) = Fintype.card I*(-log (1-r))+total k*(-log r) := by
  have hh := sub_pos.mpr hs
  unfold geometric total
  rw [Real.log_prod fun i _ => (mul_pos hh (pow_pos hr (k i))).ne']
  simp only [Real.log_mul hh.ne' (pow_ne_zero _ hr.ne'),Real.log_pow,
    sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul]
  ring


end Coupling

end Subthree.Frob
