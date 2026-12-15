import Subthree.PairOperator

/-! The squared entries of a contracted pair can be summed in either grouping. -/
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

namespace Trim
open Retain
open Localize.Fork (same_size same_op identity_op)
open Quad (kron flatten kron_op)

open scoped Classical
variable {U H Z : Type} [Fintype U] [Fintype H] [Fintype Z] {d q t ε δ : ℝ}
  {F : I → J → K → ℝ} {G : U → V → K → ℝ}

lemma reshape_norm {M : Matrix (I × J) (K × L) ℝ} {N : Matrix (I × K) (J × L) ℝ}
    (h : ∀ i j k l, M (i,j) (k,l) = N (i,k) (j,l)) :
    ‖M‖ = ‖N‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_square,norm_square]
  simp only [Fintype.sum_prod_type,h]
  exact sum_congr rfl fun _ _ => sum_comm

lemma paired_size (F : I → J → K → ℝ) :
    ‖paired F‖ = ‖(leg F)ᵀ * leg F‖ := by
  rw [← gram_norm]
  have h : ‖paired F‖ = ‖(leg F * (leg F)ᵀ).submatrix
      (Equiv.prodComm J K) (Equiv.prodComm J K)‖ := by
    apply reshape_norm
    intro i j k l
    rfl
  refine h.trans (Eq.symm ?_)
  exact same_size (Equiv.prodComm J K) (Equiv.prodComm J K) (fun _ _ => rfl)

lemma product_sums (f : I → ℝ) (g : K → ℝ) :
    (∑ i, f i)*(∑ k, g k) = ∑ p : I × K, f p.1 * g p.2 := by
  rw [Fintype.sum_prod_type,Finset.sum_mul_sum]

end Trim

end Residual

end Subthree.Frob
