import Subthree.OuterFactors

/-! A removed matrix factored through a bounded inverse has controlled operator norm at a crossing cut. -/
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

namespace Trim
open Retain
open Localize.Fork (same_size same_op identity_op)
open Quad (kron flatten kron_op)

open Slots
open scoped Classical
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty I]
  {S T B C₀ D E : Finset A} {z y : Vec (A → I)}
  {d q t ε δ : ℝ}

lemma crossed_deletion (h₁ : Together B C₀ S) (h₂ : Together D E Sᶜ)
    (h₃ : Together B D T) (h₄ : Together C₀ E Tᶜ)
    {R : Matrix (Key Sᶜ I) (Key S I) ℝ} (hr : Op R b)
    (hy : cut S y = cut S z * R * cut S z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : Op (cut C₀ z) a) (hl : Op (cut D z) a) :
    Op (cut T y) (a*(b*a)) := by
  have hw : Op (wire (upper h₁ z) Rᵀ (lower h₂ z)) (a*(b*a)) :=
    wire_op (upper_op h₁ ha hu) (Op.transpose hr hb) (lower_op h₂ hl) ha hb ha
  intro _ _ Z
  refine cut_op (h₃.join I).symm (h₄.join I).symm ?_ hw Z
  intro x
  rw [← cut_pick S y,hy,Together.split,Together.split,wire,Matrix.of_apply,Matrix.mul_apply]
  refine sum_congr rfl fun l _ => ?_
  rw [lower,Matrix.of_apply,h₂.read,mul_comm,Matrix.mul_apply]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [upper,Matrix.of_apply,h₁.read,Matrix.transpose_apply,mul_comm]

end Trim

end Residual

end Subthree.Frob
