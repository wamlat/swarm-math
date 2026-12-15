import Subthree.GaussianLayers

/-! The squared norms of the combined layers sum to the kernel quadratic form. -/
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

def combine (w : W → ℝ) (v : W → Vec I) := ∑ i, w i • v i

lemma combine_energy (w : W → ℝ) (v : W → Vec I) (b : ℝ) :
    ‖combine w v‖^2/b = ∑ i, ∑ j, w i*(⟪v i,v j⟫/b)*w j := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [combine,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,sum_div]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [real_inner_comm (v i)]; ring

lemma layer_series (μ : Weights W) (x : W → Vec I) (ℓ : ℝ) (j : W) (w : W → ℝ) :
    HasSum (fun m => ‖combine w (layer μ x ℓ j m)‖^2 / weight ℓ m)
      (quadratic (gauss μ x ℓ) w) := by
  simp only [combine_energy,quadratic]
  exact hasSum_sum fun i _ => hasSum_sum fun k _ =>
    ((layer_pair μ x ℓ j i k).mul_left (w i)).mul_right (w k)

lemma layer_energy (μ : Weights W) (x : W → Vec I) (hl : 0 < ℓ)
    (j : W) (w : W → ℝ) (s : Finset ℕ) :
    ∑ m ∈ s, ‖combine w (layer μ x ℓ j m)‖^2 / weight ℓ m ≤
      quadratic (gauss μ x ℓ) w := by
  have he := layer_series μ x ℓ j w
  exact (he.summable.sum_le_tsum s fun i _ =>
    div_nonneg (sq_nonneg _) (weight_pos hl i).le).trans_eq he.tsum_eq


end Coupling

end Subthree.Frob
