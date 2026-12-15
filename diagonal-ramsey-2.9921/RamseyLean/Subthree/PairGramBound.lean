import Subthree.PairGramIdentity

/-! When both triples split, either side of each split can provide its small fourth norm. -/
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

lemma paired_small (hh : Op (baseLeg F) b) (hr : Op (leg (reverseLeg F)) b)
    (hf : ‖(leg F)ᵀ * leg F‖ ≤ ε) (hb : 0 ≤ b) :
    ‖(paired F)ᵀ * paired F‖ ≤ b^2*ε := by
  rw [← gram_norm]
  apply (paired_op hh hr hb _).trans
  rw [Matrix.frobenius_norm_transpose,paired_size]
  exact mul_le_mul_of_nonneg_left hf (sq_nonneg _)

lemma paired_small_rev (hh : Op (baseLeg F) b) (hr : Op (leg F) b)
    (hf : ‖(leg (reverseLeg F))ᵀ * leg (reverseLeg F)‖ ≤ ε) (hb : 0 ≤ b) :
    ‖(paired F)ᵀ * paired F‖ ≤ b^2*ε := by
  rw [paired_symmetry]
  apply paired_small _ hr hf hb
  intro _ _ X
  refine same_op (Equiv.refl _) (Equiv.prodComm I J) ?_ hh X
  exact fun _ _ => rfl

lemma bond_small (hf : ‖(paired F)ᵀ * paired F‖ ≤ ε)
    (hg : ‖(paired G)ᵀ * paired G‖ ≤ ε) :
    ‖(bond F G)ᵀ * bond F G‖ ≤ ε := by
  have he := (norm_nonneg _).trans hf
  rw [bond_gram]
  apply le_of_sq_le_sq _ he
  rw [sq ε]
  exact (cross_bound _ _).trans (mul_le_mul hf hg (norm_nonneg _) he)

end Trim

end Residual

end Subthree.Frob
