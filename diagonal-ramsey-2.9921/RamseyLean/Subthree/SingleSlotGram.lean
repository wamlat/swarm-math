import Subthree.OrientRanks

/-! The single-slot Gram matrix has operator norm at most the prior covariance bound. -/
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

namespace Retain
variable {d q B M ξ ε δ η₁ D : ℝ}
  {X : Matrix I J ℝ} {Y : Matrix J K ℝ} {A : Matrix I J ℝ} {Z : Matrix K L ℝ}

variable {A B C₀ D₀ : Type}
  {ι κ : D₀ → Type}

lemma single_slot [Fintype A] [DecidableEq A] (ha : Fintype.card A = 1)
    (hp : Prior μ x n d b a C) :
    Op (flat (glue (side A) I) (moment μ (copiesOf (A ⊕ A) x) (fun _ => 1))) (b/n) := by
  obtain ⟨u,hu⟩ := Fintype.card_eq_one_iff.mp ha
  let _ : Unique A := ⟨⟨u⟩,hu⟩
  have he : flat (glue (side A) I) (moment μ (copiesOf (A ⊕ A) x) (fun _ => 1)) =
      Slots.relabel (Quad.cov μ x (fun _ => 1)) (Equiv.funUnique A I).symm
        (Equiv.funUnique A I).symm := by
    ext i j
    rw [reshape_moment,general_cross]
    simp only [one_index,Slots.relabel,Matrix.submatrix_apply,Quad.cov_entry]
    rfl
  rw [he]
  intro _ _ Z
  exact Slots.relabel_op hp.covariance (div_pos hp.cost hp.power).le _ _ Z

end Retain

end Residual

end Subthree.Frob
