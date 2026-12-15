import Subthree.RootedRenameSubset

/-! The rooted recursion is invariant under arbitrary finite slot equivalences. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

variable {u v : Space (Slots A I)} {u' v' : Space (Slots B I)} {e : A ≃ B}
open Cells
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {L : Type} {s : A → L} {t : B → L} (X Y : Side μ I L)
open MeasureTheory
variable {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} {p : ℕ → Level W}
  (D : Trajectory μ p ρ) (z : Z)

theorem identity_rename (h : ∀ a, t (e a) = s a) (a : A)
    (hv : Identity D (X.take t) (Y.take t) (e a) z) :
    Identity D (X.take s) (Y.take s) a z := by
  unfold Identity at *
  rw [moment_rename X Y h] at hv
  refine hv.trans ?_
  symm
  apply Finset.sum_equiv (e.arrowCongr (Equiv.refl Prop))
  · intro r
    simp [choices,Equiv.arrowCongr_apply]
  intro r _
  let q := e.arrowCongr (Equiv.refl Prop) r
  have hq : ∀ b, r b ↔ q (e b) := by simp [q,Equiv.arrowCongr_apply]
  rw [block_rename X Y h hq,rest_rename X Y h hq]

end Subthree.Frob.Tensor.Rooted
