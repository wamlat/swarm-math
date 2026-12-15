import Subthree.OtherFixedInput

/-! Either choice of the fully evaluated branch yields the same estimate by the fourth powers of two sections. -/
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
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {P : Finset A} {Q : Finset B} {S : Finset (A ⊕ B)}

variable [Nonempty H]
  {T₀ : Matrix I (J × K) ℝ} {L₀ : Matrix J (A → H) ℝ} {R₁ : Matrix K (B → H) ℝ}
  {X : A → W → Vec H} {Y : B → W → Vec H}

lemma left_active (h : P.disjSum (univ : Finset B) = S)
    (hl : quartic μ (response L₀ X P) ≤ a)
    (hr : quartic μ (fun i => sectionMat μ n z x y (evaluate R₁ Y i)) ≤ a) :
    partialCost μ (tree (form μ n x y z) L₀ R₁) (Sum.elim X Y) S ≤ a := by
  rw [tree_partial h]
  simp only [response_full,norm_fixed μ n x y z _ _ (full_card B H)]
  exact quartic_product hr hl

lemma right_active (h : (univ : Finset A).disjSum Q = S)
    (hl : quartic μ (fun i => sectionMat μ n y x z (evaluate L₀ X i)) ≤ a)
    (hr : quartic μ (response R₁ Y Q) ≤ a) :
    partialCost μ (tree (form μ n x y z) L₀ R₁) (Sum.elim X Y) S ≤ a := by
  rw [tree_partial h]
  simp only [response_full,norm_fixed_left μ n x y z _ _ (full_card A H)]
  exact quartic_product hl hr

end Fork

end Localize

end Residual

end Subthree.Frob
