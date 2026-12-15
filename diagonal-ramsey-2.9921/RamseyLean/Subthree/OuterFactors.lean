import Subthree.JoinIndices

/-! The two external maps of the discarded tensor are exactly the flattenings at the two difference sets. -/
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

def upper (h : Together B C₀ S) (z : Vec (A → I)) :
    Matrix (Key B I × Key Sᶜ I) (Key C₀ I) ℝ :=
  Matrix.of fun i j => cut S z (h.join I (i.1,j)) i.2

def lower (h : Together D E Sᶜ) (z : Vec (A → I)) :
    Matrix (Key D I) (Key S I × Key E I) ℝ :=
  Matrix.of fun i j => cut S z j.1 (h.join I (i,j.2))

lemma upper_op (h : Together B C₀ S) (ha : 0 ≤ a)
    (hz : Op (cut C₀ z) a) : Op (upper h z) a := by
  have ht : Op (upper h z)ᵀ a := by
    intro _ _ Z
    refine op_of_cut (Equiv.refl _) (h.swap.out.swap.join I).symm ?_ hz Z
    intro x
    rw [Together.split,Equiv.refl_apply,Matrix.transpose_apply,upper,Matrix.of_apply,
      h.read,cut_pick]
  intro _ _ Z
  simpa only [Matrix.transpose_transpose] using Op.transpose ht ha Z

lemma lower_op (h : Together D E Sᶜ) (hz : Op (cut D z) a) : Op (lower h z) a := by
  intro _ _ Z
  refine op_of_cut (Equiv.refl _) (h.across.join I).symm ?_ hz Z
  intro x
  rw [Together.split,Equiv.refl_apply,lower,Matrix.of_apply,h.read,cut_pick]

end Trim

end Residual

end Subthree.Frob
