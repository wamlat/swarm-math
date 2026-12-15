import Subthree.TreeOperator

/-! Contraction against the active slots has the same squared norm as the central tensor applied to both branch responses. -/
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

def response (L : Matrix J (A → H) ℝ) (X : A → W → Vec H) (P : Finset A) (i : W) :=
  side (slice L P) (partialWord X P i)

lemma tree_partial (h : P.disjSum Q = S) (μ : Weights W)
    (T : Matrix I (J × K) ℝ) (L : Matrix J (A → H) ℝ) (R : Matrix K (B → H) ℝ)
    (X : A → W → Vec H) (Y : B → W → Vec H) :
    partialCost μ (tree T L R) (Sum.elim X Y) S = μ.mean
      (fun i => ‖T*kron (response L X P i) (response R Y Q i)‖^2) := by
  unfold partialCost energy
  apply congrArg μ.mean
  funext i
  have hh := same_action (Equiv.prodCongr (Equiv.refl I) (jointKeys (joint_compl h) H))
    (jointKeys h H) (tree_slice h T L R) (joint_partial h X Y i)
  rw [hh,graft_norm]
  rfl

lemma tree_both (h : P.disjSum Q = S) (ht : ThreeOps μ n x y z b)
    (hl : quartic μ (response L₀ X P) ≤ a) (hr : quartic μ (response R₁ Y Q) ≤ a) :
    partialCost μ (tree (form μ n x y z) L₀ R₁) (Sum.elim X Y) S ≤ b^2*a := by
  rw [tree_partial h]
  exact ht.two_leg_mean hl hr

end Fork

end Localize

end Residual

end Subthree.Frob
