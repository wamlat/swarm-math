import Subthree.OneDeletion

/-! Nested and disjoint cuts preserve the earlier operator estimates. -/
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

def Compatible (S T : Finset A) : Prop := S ⊆ T ∨ T ⊆ S ∨ Disjoint S T

lemma Deletion.size (h : Deletion S z y a) : ‖y‖ ≤ ‖z‖ := by
  rw [← cut_size S,← cut_size S z]
  exact Shrink.size h.left

lemma Deletion.action (h : Deletion S z y a) (hc : Compatible S T) :
    Acts T z y ∨ Acts Tᶜ z y := by
  rcases hc with hs|ht|hd
  · exact Or.inl (h.left.mono hs)
  · exact Or.inr (h.right.mono (compl_le_compl ht))
  exact Or.inr (h.left.mono fun i hi => mem_compl.mpr (disjoint_left.mp hd hi))

lemma Deletion.preserve (h : Deletion S z y a) (hc : Compatible S T)
    (hb : 0 ≤ b) (hz : Op (cut T z) b) : Op (cut T y) b := by
  rcases h.action hc with hp|hp
  · intro _ _ X
    exact Shrink.op hp hz X
  intro _ _ X
  exact complement_back hb (Shrink.op hp (complement_op hb hz)) X

end Trim

end Residual

end Subthree.Frob
