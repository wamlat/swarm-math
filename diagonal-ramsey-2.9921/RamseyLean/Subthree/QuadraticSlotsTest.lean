import Subthree.QuadraticPairing

/-! Pass the spectral bound through any two-slot realization. -/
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

variable [DecidableEq I] [DecidableEq W] {F : Matrix J W ℝ} {ρ : ℝ}
open Band

lemma slots_test {E : Type} [Fintype E] [DecidableEq E] (ha : Fintype.card E = 2)
    {U : Matrix (E → I) K ℝ} {Q : Matrix K (E → I) ℝ}
    (ht : RankTest μ x n B δ (ε^2)) (hd : 0 < δ) (he : 0 < ε)
    (hu : Op U q) (hq : 0 ≤ q) (ho : Op Q 1) (hs : ‖Q‖^2 ≤ B*n^2)
    (hm : gramMoment μ x 4 ≤ M) :
    |⟪flat (glue (side E) I) (moment μ (copiesOf (E ⊕ E) x) (fun _ => 1)),U*Q⟫| ≤
      ε*‖U‖ + q*(M/δ) := by
  obtain ⟨P,hp,hg⟩ := two_slot_gram ha μ x
  rw [hg,transport]
  have hp' : Op Pᵀ 1 := Op.transpose hp zero_le_one
  have hb : Op (Pᵀ*U) q := by
    intro _ _ Z
    simpa only [one_mul] using Op.trans hp' zero_le_one hu Z
  have h₁ : ‖Q*P‖^2 ≤ B*n^2 :=
    (pow_le_pow_left₀ (norm_nonneg _) ((Op.right hp zero_le_one _).trans_eq (one_mul _)) 2).trans hs
  apply (quadratic_test ht hd he hb hq (Op.compose_one ho hp) h₁ hm).trans
  exact add_le_add (mul_le_mul_of_nonneg_left ((hp' U).trans_eq (one_mul _)) he.le) le_rfl

end Retain

end Residual

end Subthree.Frob
