import Subthree.LeafResponse

/-! The section and the partial evaluation have identical fourth powers, independently of the choice of active slot. -/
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

lemma same_quartic {M : W → Matrix I J ℝ} {N : W → Matrix I K ℝ} (e : K ≃ J)
    (he : ∀ w i k, M w i (e k) = N w i k) : quartic μ M = quartic μ N := by
  have hh (w : W) : M w * (M w)ᵀ = N w * (N w)ᵀ := by
    ext i j
    rw [Matrix.mul_apply,Matrix.mul_apply,← e.sum_comp]
    simp only [Matrix.transpose_apply,he]
  simp only [quartic,hh]

lemma node_quartic (μ : Weights W) (n : ℝ) (y : W → Vec J)
    (X Y : Bool → W → Vec H) (c : Bool) :
    quartic μ (response (node μ n y X) Y {c}) =
      quartic μ (fun i => sectionMat μ n (X c) y (X (!c)) (Y c i)) :=
  same_quartic (other c H) (node_response μ n y X Y c)

lemma small_node (h : ∀ c, quartic μ (fun i => sectionMat μ n (X c) y (X (!c)) (Y c i)) ≤ a) :
    SmallBranch μ (node μ n y X) Y a := by
  constructor
  intro P hp
  rcases bool_cut P hp with rfl|rfl
  · rw [node_quartic]
    exact h false
  · rw [node_quartic]
    exact h true

end Fork

end Localize

end Residual

end Subthree.Frob
