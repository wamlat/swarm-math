import Subthree.FamilyCompression

/-! The table of compressed matrices is obtained by a Kronecker contraction. -/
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

variable {A : J → Matrix I I ℝ} {F : Matrix I I ℝ}

omit [Fintype J] in
lemma compress_table (hf : IsProj F) (A : J → Matrix I I ℝ) :
    table (compress F A) = Quad.kron F F * table A := by
  ext ⟨i,k⟩ j
  let z := Tensor.vec fun p : I × I => A j p.1 p.2
  have hv : Quad.flatten z = A j := rfl
  have he := Quad.kron_action F F z
  rw [hv,hf.symm,← Matrix.mul_assoc] at he
  exact congrArg (fun M : Matrix I I ℝ => M i k) he.symm

lemma compress_gram (hf : IsProj F) (A : J → Matrix I I ℝ) :
    ((table A)ᵀ * table A -
      (table (compress F A))ᵀ * table (compress F A)).PosSemidef := by
  rw [compress_table hf]
  apply gram_order
  intro L _ Z
  simpa only [one_mul] using Quad.kron_op hf.bound hf.bound zero_le_one zero_le_one Z

lemma compress_trace (hf : IsProj F) (A : J → Matrix I I ℝ) :
    (sumGram (compress F A)).trace ≤ (sumGram A).trace := by
  rw [trace_sumGram,trace_sumGram,← gram_columns,← gram_columns]
  exact trace_le (compress_gram hf A)

lemma compress_norm (hf : IsProj F) (A : J → Matrix I I ℝ) :
    ‖sumGram (compress F A)‖ ≤ ‖sumGram A‖ := by
  apply (frob_le (sumGram_pos _) (compression_order hf A)).trans
  apply (Op.right hf.bound zero_le_one _).trans
  rw [one_mul]
  exact (hf.bound _).trans_eq (one_mul _)

lemma compress_op (hf : IsProj F) (ha : 0 ≤ a) (h : Op (F*sumGram A*F) a) :
    Op (sumGram (compress F A)) a :=
  op_le (sumGram_pos _) (compression_order hf A) ha h


end Residual

end Subthree.Frob
