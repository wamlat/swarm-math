import Subthree.GatherCoordinates

/-! Extraction from the direct sum is contractive and recovers each original coordinate difference. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

open Tensor Coupling Overlaps Observe Residual

variable {W A J : Type} [Fintype W] [Fintype A] [Fintype J] {μ : Weights W}
  {K : A → Type} [∀ i, Fintype (K i)] {z : ∀ i, W → Vec (K i)} {a b c N L₀ : ℝ}

def extractPart (K : A → Type) (i : A) : Matrix (K i) (Σ i, K i) ℝ :=
  Matrix.of fun j p => if p = ⟨i,j⟩ then 1 else 0

lemma extract_op (K : A → Type) [∀ i, Fintype (K i)] (i : A) :
    Op (extractPart K i) 1 := by
  apply Op.of_action zero_le_one
  intro v
  simp only [extractPart,Matrix.of_apply,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,
    ite_true,one_pow]
  rw [Fintype.sum_sigma]
  exact single_le_sum (f := fun i => ∑ j, (v ⟨i,j⟩)^2)
    (fun _ _ => by positivity) (mem_univ i)

omit [Fintype W] in
lemma extract_gather (z : ∀ i, W → Vec (K i)) (i : A) (w : W) :
    extractPart K i * gather z w = z i w := by
  ext j k
  cases k
  simp [Matrix.mul_apply,extractPart,gather,Tensor.vec]

omit [Fintype W] in
lemma extract_delta (z : ∀ i, W → Vec (K i)) (i : A) (u v : W) :
    extractPart K i * (gather z u - gather z v) = z i u-z i v := by
  rw [Matrix.mul_sub,extract_gather,extract_gather]

end Slots

end Subthree.Frob
