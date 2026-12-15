import Subthree.BandEnergyTrace

/-! The partial trace is positive, preserves sums and evaluates directly on a Kronecker product. -/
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

omit [Fintype I] in
lemma partial_sum (A : J → Matrix (I × K) (I × K) ℝ) :
    partialTrace (∑ j, A j) = ∑ j, partialTrace (A j) := by
  ext i l
  simp only [partialTrace,Matrix.of_apply,Matrix.sum_apply]
  rw [sum_comm]

omit [Fintype I] in
lemma partial_sub (A B : Matrix (I × K) (I × K) ℝ) :
    partialTrace (A-B) = partialTrace A - partialTrace B := by
  ext i l
  simp only [partialTrace,Matrix.of_apply,Matrix.sub_apply,sum_sub_distrib]

omit [Fintype I] in
lemma partial_kron (A : Matrix I I ℝ) (B : Matrix K K ℝ) :
    partialTrace (Quad.kron A B) = B.trace • A := by
  ext i l
  change ∑ k, A i l * B k k = _
  rw [← mul_sum,Matrix.smul_apply,smul_eq_mul,mul_comm]
  rfl

omit [Fintype I] in
lemma partial_pos {M : Matrix (I × K) (I × K) ℝ} (hp : M.PosSemidef) :
    (partialTrace M).PosSemidef := by
  have he : partialTrace M = ∑ k : K, M.submatrix (fun i => (i,k)) (fun j => (j,k)) := by
    ext i j
    simp only [partialTrace,Matrix.of_apply,Matrix.sum_apply,Matrix.submatrix_apply]
  rw [he]
  exact Matrix.posSemidef_sum _ fun k _ => hp.submatrix _


end Residual

end Subthree.Frob
