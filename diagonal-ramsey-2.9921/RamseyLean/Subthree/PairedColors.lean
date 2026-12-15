import Subthree.DoubledGram

/-! Different colors on two specified slots of each triple force every required cut to meet both triples. -/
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

open Coupling Observe
variable {p : A} {U₀ D₀ : Finset (Rest p)} {F : ℕ → ℝ} {X : A → W → Vec I}
  {L₀ τ H₀ : ℝ}

open Localize.Fork (jointKeys joint_whole joint_compl joinInput empty_unique noKeys)
variable {Z : Matrix I (A → I) ℝ} {P Q : Finset A} {R₀ : Finset (A ⊕ A)}
  {Y : A → W → Vec I}

abbrev Leaves (p : A) := Rest (Sum.inl p : A ⊕ A)

def leftLeaf (j : Rest p) : Leaves p :=
  ⟨Sum.inl j.val,fun h => j.property (Sum.inl.inj h)⟩

def rightLeaf (j : Rest p) : Leaves p := ⟨Sum.inr j.val,by simp⟩

def tint (j : Rest p) : Finset (Leaves p) := {leftLeaf j,rightLeaf j}

omit [Fintype A] in
lemma tint_out {j k : Rest p} (hne : k ≠ j) :
    leftLeaf k ∉ tint j ∧ rightLeaf k ∉ tint j := by
  have h : k.val ≠ j.val := fun e => hne (Subtype.ext e)
  simp [tint,leftLeaf,rightLeaf,h]

omit [Fintype A] [DecidableEq A] in
lemma met_pair {U : Finset (Leaves p)} {j : Rest p} (hl : leftLeaf j ∈ U)
    (hr : rightLeaf j ∈ U) :
    (promoted U).toLeft.Nonempty ∧ (promoted U).toRight.Nonempty :=
  ⟨⟨j.val,mem_toLeft.mpr ((promoted_mem U (leftLeaf j)).mpr hl)⟩,
    ⟨j.val,mem_toRight.mpr ((promoted_mem U (rightLeaf j)).mpr hr)⟩⟩

lemma tint_met {j k : Rest p} (hne : k ≠ j) {U : Finset (Leaves p)}
    (hm : Uᶜ ⊆ tint j ∨ Uᶜ ⊆ (tint j)ᶜ) :
    (promoted U).toLeft.Nonempty ∧ (promoted U).toRight.Nonempty := by
  rcases hm with h|h
  · have hx (i : Leaves p) (hi : i ∉ tint j) : i ∈ U := by
      by_contra he
      exact hi (h (mem_compl.mpr he))
    exact met_pair (hx _ (tint_out hne).1) (hx _ (tint_out hne).2)
  have hx (i : Leaves p) (hi : i ∈ tint j) : i ∈ U := by
    by_contra he
    exact mem_compl.mp (h (mem_compl.mpr he)) hi
  exact met_pair (j := j) (hx _ (by simp [tint])) (hx _ (by simp [tint]))

end Trim

end Residual

end Subthree.Frob
