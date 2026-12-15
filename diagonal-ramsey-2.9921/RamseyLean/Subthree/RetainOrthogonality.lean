import Subthree.RetainBounds

/-! The uniform orthogonality properties for all real constants require only countably many simultaneous tests. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)

def SquaresAt (D : RowOp R.Row R.pwr) (L : Filter ℕ) : Prop :=
  ∀ (k : ℕ) {A B ε : ℝ}, 1 ≤ A → 0 ≤ B → 0 < ε →
    ∀ᶠ i in L, ∀ {I : Type} [Fintype I] (x : R.Row i → Tensor.Vec I),
      Fintype.card I ≤ k*R.pwr i → Quad.Fit (R.rowWeights i) x (R.pwr i) A B →
      |R.squareTest D i x| ≤ ε

def CountsAt (D : RowOp R.Row R.pwr) (L : Filter ℕ) : Prop :=
  ∀ (k l : ℕ) (A B : ℝ) {ε : ℝ}, 0 < ε →
    ∀ᶠ i in L, ∀ {I : Type} [Fintype I] (f g : R.Row i → I → ℝ),
      Labels.Family (R.rowWeights i) f (R.pwr i) k A →
      Labels.Family (R.rowWeights i) g (R.pwr i) l B →
      |R.countTest D i f g| ≤ ε

variable {R} {D : RowOp R.Row R.pwr}

lemma NoSquares.keep (h : R.NoSquares D) : Retain (R.SquaresAt D) := by
  have hu := Retain.schedule fun m => h (m+1) (A := m+1) (B := m+1)
    (le_add_of_nonneg_left (Nat.cast_nonneg m)) (by positivity) (allowance_pos m)
  apply hu.mono
  intro L hL k A B ε _ _ he
  obtain ⟨m,hm,hb,hε⟩ := Retain.budget k (max A B) he
  filter_upwards [hL m] with i hi I _ x hI hx
  exact (hi x (hI.trans (Nat.mul_le_mul_right _ hm))
    ⟨hx.power,fun w => (hx.length w).trans (le_max_left _ _ |>.trans hb),
      hx.fourth.trans ((le_max_right _ _).trans hb)⟩).trans hε

lemma NoCounts.keep (h : R.NoCounts D) : Retain (R.CountsAt D) := by
  have hu := Retain.schedule fun m => h (m+1) (m+1) (m+1) (m+1) (allowance_pos m)
  apply hu.mono
  intro L hL k l A B ε he
  obtain ⟨m,hm,hb,hε⟩ := Retain.budget (max k l) (max A B) he
  filter_upwards [hL m] with i hi I _ f g hf hg
  exact (hi f g (hf.enlarge ((le_max_left _ _).trans hm) ((le_max_left _ _).trans hb))
    (hg.enlarge ((le_max_right _ _).trans hm) ((le_max_right _ _).trans hb))).trans hε

end Subthree.Run
