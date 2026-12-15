import Subthree.ListApproxCut

/-! Finite transfer from a row list to a single column list.
The approximating coefficient is common to all graphs with the same
bounds. All errors are in squared normalized Frobenius norm. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Signs
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {R : W → V → ℝ} {X : Matrix W I ℝ}
  {s a b c d u η : ℝ}
variable {f : W → I → ℝ} {n k : ℕ} {C : ℝ}
variable {B : ℝ} {g : V → I → ℝ}
variable {δ M : ℝ}

def transferError (n k : ℕ) (b B C δ a : ℝ) :=
  sharpCost n k k b B C C (2*δ) + 4*B*(massBound k C/a^2)

theorem finite_transfer (ht : TransferTest μ ν R b B)
    (h : Bounds ν μ (Weighted.flip R) n b d) (hf : Family μ f n k C)
    (ha : 0 < a) (hδ : 0 < δ) (hd : 2*δ ≤ 1) :
    ∃ g : V → I → ℝ,
      Family ν g n (responseWidth k a (δ^2)⁻¹ d) (responseConstant B a (δ^2)⁻¹ d) ∧
      (n:ℝ)⁻¹ * ‖(encode μ ν R)ᵀ * rows μ f - (-(d*C)) • rows ν g‖^2 ≤
        transferError n k b B C δ a := by
  obtain ⟨X,hx,he⟩ := list_cut hf ha
  have hm := mul_pos h.pos hf.constant
  let g := output δ (d*C) (response μ R X)
  have hg := output_family h ht.transpose.op ht.bound.le hf ha hx hδ hm
  refine ⟨g,hg,?_⟩
  have hw := window_energy ν (signal μ R f) (response μ R X) hδ hm (signal_cap h hf)
  have hb := ht.small hf (show 0 < 2*δ by positivity) hd
  have hy := response_distance ht.op ht.bound f X
  have hz : ‖(encode μ ν R)ᵀ * rows μ f - (-(d*C)) • rows ν g‖ =
      ‖rows ν (signal μ R f) - (d*C) • rows ν g‖ := by
    rw [signal_matrix,neg_smul,← norm_neg (-(_ * _) - _),neg_sub,sub_neg_eq_add,sub_neg_eq_add,
      add_comm]
  rw [hz]
  apply (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans
  rw [mul_add]
  apply add_le_add hb
  have hp := ht.bound
  have hm' := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ (n:ℝ)⁻¹)
  linarith only [hm',mul_le_mul_of_nonneg_left he hp.le]

end Subthree.Frob
