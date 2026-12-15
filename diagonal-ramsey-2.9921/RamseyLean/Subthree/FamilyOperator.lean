import Subthree.FamilySchwarz

/-! The lifted map on matrix space has operator norm bounded by the sum of squares. -/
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

def liftFamily (A : J → Matrix I K ℝ) : Matrix (I × I) (K × K) ℝ :=
  ∑ j, Quad.kron (A j) (A j)

omit [Fintype I] in
lemma family_action (A : J → Matrix I K ℝ) (z : Vec (K × K)) :
    Quad.flatten (liftFamily A * z) =
      ∑ j, A j * Quad.flatten z * (A j)ᵀ := by
  rw [liftFamily,Matrix.sum_mul]
  simp_rw [Matrix.mul_assoc,← Quad.kron_action]
  ext i k
  simp only [Quad.flatten,flat,Matrix.of_apply,Matrix.sum_apply]

lemma family_op (hs : ∀ j, (A j)ᵀ = A j) (ho : Op (sumGram A) a) (ha : 0 ≤ a) :
    Op (liftFamily A) a := by
  apply op_of_cols ha
  intro z
  rw [← flat_norm (Equiv.refl _) (liftFamily A*z),← flat_norm (Equiv.refl _) z]
  change ‖Quad.flatten (liftFamily A*z)‖ ≤ a*‖Quad.flatten z‖
  let Y := Quad.flatten (liftFamily A*z)
  rcases (norm_nonneg Y).eq_or_lt with hz|hp
  · exact hz.symm.trans_le (by positivity)
  apply le_of_mul_le_mul_right _ hp
  change ‖Y‖*‖Y‖ ≤ _
  rw [← sq,← real_inner_self_eq_norm_sq]
  exact (congrArg (fun M => ⟪M,Y⟫) (family_action A z)).trans_le
    (family_schwarz hs ho ha _ Y)


end Residual

end Subthree.Frob
