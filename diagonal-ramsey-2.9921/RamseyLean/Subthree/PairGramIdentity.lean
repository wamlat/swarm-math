import Subthree.PairReshape

/-! The Gram matrix of the contraction is a reshaping of the product of two paired arrays. -/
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

omit [Fintype J] [Fintype V] in
lemma bond_gram_entry (F : I → J → K → ℝ) (G : U → V → K → ℝ)
    (j l : J) (v w : V) :
    ((bond F G)ᵀ * bond F G) (j,v) (l,w) =
      (paired F * (paired G)ᵀ) (j,l) (v,w) := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,paired,bond,Matrix.of_apply,rotate,
    product_sums]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  exact sum_congr rfl fun q _ => mul_mul_mul_comm _ _ _ _

theorem bond_gram (F : I → J → K → ℝ) (G : U → V → K → ℝ) :
    ‖(bond F G)ᵀ * bond F G‖ = ‖paired F * (paired G)ᵀ‖ :=
  reshape_norm fun i j k l => bond_gram_entry F G i k j l

omit [Fintype I] [Fintype K] in
lemma rotate_pair (F : I → J → K → ℝ) :
    paired (rotate F) = (paired (reverseLeg F))ᵀ := rfl

lemma paired_symmetry (F : I → J → K → ℝ) :
    ‖(paired F)ᵀ * paired F‖ = ‖(paired (reverseLeg F))ᵀ * paired (reverseLeg F)‖ := by
  rw [paired,bond_gram,rotate_pair,Matrix.transpose_transpose]

end Trim

end Residual

end Subthree.Frob
