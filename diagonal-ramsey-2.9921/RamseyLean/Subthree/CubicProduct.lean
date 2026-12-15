import Subthree.ProductNorms

/-! Join three copies in alternating orientation. The cubic map has one Frobenius cost and two operator costs. -/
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

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}

variable {A : K → Matrix J I ℝ}

namespace SplitBounds
variable (h : SplitBounds A n D K₁)
include h

def chain (A : K → Matrix J I ℝ) := connect A (connect (fun k => (A k)ᵀ) A)

lemma chain_op : Op (table (chain A)) (K₁^3) := by
  rw [show K₁^3 = K₁*(K₁*K₁) by ring]
  exact connect_op h.left h.pos.le
    (connect_op (A := fun k => (A k)ᵀ) h.right h.pos.le h.centre h.pos.le)
    (mul_nonneg h.pos.le h.pos.le)

lemma chain_size : ‖table (chain A)‖ ≤ K₁^2*(n*D) := by
  have hh : Op (sumGram (fun k => ((A k)ᵀ)ᵀ)) (K₁^2) := by
    simp only [Matrix.transpose_transpose]
    exact h.left
  rw [sq,mul_assoc]
  exact (connect_size h.right h.pos.le _).trans
    (mul_le_mul_of_nonneg_left ((connect_size (A := fun k => (A k)ᵀ) hh h.pos.le A).trans
      (mul_le_mul_of_nonneg_left h.norm h.pos.le)) h.pos.le)

omit h in
lemma chain_eval (A : K → Matrix J I ℝ) (v : Vec K) :
    linear (chain A) (prodVec v (prodVec v v)) = linear A v * (linear A v)ᵀ * linear A v := by
  have he : linear (fun k => (A k)ᵀ) v = (linear A v)ᵀ := by
    rw [linear,linear,Matrix.transpose_sum]
    simp only [Matrix.transpose_smul]
  rw [chain,connect_product,connect_product,he,Matrix.mul_assoc]

end SplitBounds

end Localize

end Residual

end Subthree.Frob
