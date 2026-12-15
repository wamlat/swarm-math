import Subthree.TwoSlots

/-! Express a bilinear map as a tensor on two Boolean-labelled slots. -/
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
  {U H : Type} [Fintype U] [Fintype H]

namespace Fork
open Coupling Slots
open Quad (kron flatten kron_op)
open scoped Classical
variable [Nonempty H]
  {L₀ : Matrix J (Bool → H) ℝ} {R₁ : Matrix K (Bool → H) ℝ}
  {X Y : Bool → W → Vec H} {S : Finset (Bool ⊕ Bool)}

def leaf (L : Matrix J (H × H) ℝ) : Matrix J (Bool → H) ℝ :=
  Matrix.of fun j f => L j (f false,f true)

omit [Nonempty H] in
lemma leaf_op {L : Matrix J (H × H) ℝ} (hl : Op L b) : Op (leaf L) b :=
  same_op (A := leaf L) (B := L) (Equiv.refl J) (twoKeys H) (fun _ _ => rfl) hl

omit [Fintype J] [Nonempty H] [Fintype W] in
lemma leaf_evaluate (L : Matrix J (H × H) ℝ) (X : Bool → W → Vec H) (i : W) :
    evaluate (leaf L) X i = act L (X false i) (X true i) := by
  ext j k
  cases k
  rw [evaluate,act,Matrix.mul_apply,Matrix.mul_apply,← (twoKeys H).sum_comp]
  apply sum_congr rfl
  rintro ⟨s,t⟩ _
  rw [word,Tensor.vec,Matrix.of_apply,Fintype.prod_bool,mul_comm (X true i _ _)]
  rfl

lemma full_op (h : Op L₀ b) (hb : 0 ≤ b) : Op (slice L₀ univ) b := by
  have ho : Op (Slots.output L₀) b := by
    refine same_op (Equiv.refl J) (allKeys Bool H) ?_ h
    intro j u
    rw [Slots.output,Matrix.of_apply,Equiv.symm_apply_apply]
    rfl
  apply Tensor.op_of_cols hb
  intro v
  have hh := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (output_norm L₀ v)
  exact hh.symm.trans_le (ho v)

end Fork

end Localize

end Residual

end Subthree.Frob
