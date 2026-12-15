import Subthree.RootedRenameMoment

/-! The moment and connected contribution on every label pair are independent of slot names. -/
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

lemma rename_value (h : ∀ a, t (e a) = s a) (P : Level W) (a : P.Label) :
    Renames e ((X.take s).value P a) ((X.take t).value P a) := by
  intro y
  simp only [Side.value,Level.value,average,real_inner_smul_left]
  rw [show ⟪total (X.take t).full (P.event a),image y⟫ = _ from rename_mass X h (P.event a) y]
  rfl

theorem moment_rename (h : ∀ a, t (e a) = s a) :
    momentCell (X.take t) (Y.take t) = momentCell (X.take s) (Y.take s) := by
  funext P a b
  exact (rename_value X h P a).pair (rename_value Y h P b)

theorem cumulant_rename (h : ∀ a, t (e a) = s a) :
    cumulantCell (X.take t) (Y.take t) = cumulantCell (X.take s) (Y.take s) := by
  funext P a b
  exact (rename_value X h P a).prim.pair (rename_value Y h P b).prim

end Subthree.Frob.Tensor.Rooted
