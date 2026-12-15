import Subthree.ContractTriples

/-! Bound the contraction in either orientation, including the contraction of two rotated copies of one array. -/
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

lemma bond_op (hf : Op (leg (reverseLeg F)) b) (hg : Op (leg G) b) (hb : 0 ≤ b) :
    Op (bond F G) (b^2) := by
  rw [bond_wire]
  have hh : Op ((leg (reverseLeg F)).submatrix (Equiv.prodComm I K) (Equiv.refl _)) b :=
    by
    intro _ _ X
    refine same_op (Equiv.prodComm K I) (Equiv.refl J) ?_ hf X
    exact fun _ _ => rfl
  intro _ _ X
  simpa only [one_mul,sq] using
    wire_op hh (identity_op K) (Op.transpose hg hb) hb zero_le_one hb X

lemma bond_op_rev (hf : Op (leg F) b) (hg : Op (leg (reverseLeg G)) b) (hb : 0 ≤ b) :
    Op (bond F G) (b^2) := by
  have hh : Op (bond F G)ᵀ (b^2) := bond_op (F := reverseLeg F) hf hg hb
  intro _ _ X
  simpa only [Matrix.transpose_transpose] using hh.transpose (sq_nonneg b) X

def paired (F : I → J → K → ℝ) := bond (rotate F) (rotate F)

lemma paired_op (hh : Op (baseLeg F) b) (hr : Op (leg (reverseLeg F)) b) (hb : 0 ≤ b) :
    Op (paired F) (b^2) := by
  have hp : Op (leg (reverseLeg (rotate F))) b := Op.transpose hh hb
  have hq : Op (leg (rotate F)) b :=
    by
    intro _ _ X
    refine same_op (Equiv.prodComm K I) (Equiv.refl J) ?_ hr X
    exact fun _ _ => rfl
  intro _ _ X
  exact bond_op (F := rotate F) hp hq hb X

end Trim

end Residual

end Subthree.Frob
