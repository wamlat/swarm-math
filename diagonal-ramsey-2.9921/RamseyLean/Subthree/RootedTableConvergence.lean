import Subthree.RootedTableEnergy

/-! Bounded consistent tables change by arbitrarily little in mean square after a sufficiently fine observation. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable {K : ℕ → Type} [∀ i, Fintype (K i)] {W : ℕ → Type} [∀ i, Fintype (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
open Cells
variable {P Q L : Level W} {t : Q.Label → P.Label} {a b c d M N ε : ℝ}
variable {H F G : Table W}

structure RegularTable (μ : ∀ i, Weights (W i)) (H : Table W) : Prop where
  consistent : Consistent μ H
  bounded : BddAbove (Set.range (size μ H))

lemma Consistent.monotone (h : Consistent μ H) : Monotone (size μ H) := by
  intro P Q hp
  obtain ⟨t,ht⟩ := (show Q.Finer P from hp)
  rw [← sub_nonneg,← h.gap ht]
  exact square_nn _ _ _

def gapToSup (μ : ∀ i, Weights (W i)) (H : Table W) (P : Level W) :=
  (⨆ Q, size μ H Q) - size μ H P

lemma RegularTable.small (h : RegularTable μ H) :
    Tendsto (gapToSup μ H) atTop (𝓝 0) := by
  have hv := (tendsto_atTop_ciSup h.consistent.monotone h.bounded).const_sub (⨆ Q, size μ H Q)
  rw [sub_self] at hv
  exact hv

lemma RegularTable.control (h : RegularTable μ H) (ht : ∀ i w, t (Q.tag i w) = P.tag i w) :
    square μ Q (fun a b => H Q a b - H P (t a) (t b)) ≤ gapToSup μ H P := by
  rw [h.consistent.gap ht]
  exact sub_le_sub (le_ciSup h.bounded Q) le_rfl

end Subthree.Frob.Tensor.Rooted
