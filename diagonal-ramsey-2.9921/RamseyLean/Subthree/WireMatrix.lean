import Subthree.GroupReduction

/-! Act on one factor of a pair of indices and retain the other index. -/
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
variable {U H Z : Type} [Fintype U] [Fintype H] [Fintype Z] {d q t ε δ : ℝ}
  {F : Matrix (I × K) J ℝ} {G : Matrix U (L × V) ℝ} {D : Matrix L K ℝ}

omit [Fintype J] [Fintype L] in
lemma thread_entry [DecidableEq I] (F : Matrix (I × K) J ℝ) (D : Matrix L K ℝ)
    (i : I) (l : L) (j : J) :
    (kron (1 : Matrix I I ℝ) D * F) (i,l) j = ∑ k, D l k * F (i,k) j := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,sum_eq_single_of_mem i (mem_univ _)]
  · simp [kron]
  intro i' _ hn
  simp [kron,Matrix.one_apply_ne hn.symm]

lemma thread_op [DecidableEq I] (hf : Op F a) (hd : Op D b) (hb : 0 ≤ b) :
    Op (kron (1 : Matrix I I ℝ) D * F) (b*a) := by
  intro _ _ X
  have ht := Op.trans (kron_op (identity_op I) hd zero_le_one hb)
    (mul_nonneg zero_le_one hb) hf X
  rwa [one_mul] at ht

def wire (F : Matrix (I × K) J ℝ) (D : Matrix L K ℝ) (G : Matrix U (L × V) ℝ) :
    Matrix (I × U) (J × V) ℝ :=
  Matrix.of fun x y => ∑ l, G x.2 (l,y.2) * ∑ k, D l k * F (x.1,k) y.1

end Trim

end Residual

end Subthree.Frob
