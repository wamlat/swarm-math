import Subthree.PadRegular

/-! Uniform orthogonality against all regular arrays of linear dimension, with no fixed ambient index type. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)

def NoSquares (D : RowOp R.Row R.pwr) : Prop :=
  ∀ (k : ℕ) {A B ε : ℝ}, 1 ≤ A → 0 ≤ B → 0 < ε →
    ∀ᶠ i in U, ∀ {I : Type} [Fintype I] (x : R.Row i → Tensor.Vec I),
      Fintype.card I ≤ k*R.pwr i → Quad.Fit (R.rowWeights i) x (R.pwr i) A B →
      |R.squareTest D i x| ≤ ε

theorem no_squares (j : Bool) {D : RowOp R.Row R.pwr}
    (hd : D.Positive) (hb : D.Dominated (R.matrixFactor j))
    (ho : D.elem ∈ (Generator.generated R.quadRows)ᗮ) : R.NoSquares D := by
  intro k A B ε ha hb' he
  filter_upwards [R.uniform_squares j hd hb ho k ha hb' he,
    R.pwr_limit.eventually (eventually_ge_atTop k)] with i hi hk I _ x hI hx
  have ht : k * R.pwr i ≤ Fintype.card (R.quadIndex i) := by
    change k * R.pwr i ≤ Fintype.card (Fin ((R.pwr i)^2))
    rw [Fintype.card_fin,pow_two]
    exact Nat.mul_le_mul_right _ hk
  obtain ⟨y,hy,hs,he⟩ := hx.relocate hI ht
  simpa only [squareTest,he] using hi y hy hs

theorem part_no_squares (E : Projector R.Row) (j : Bool)
    (ho : (R.part E j).elem ∈ (Generator.generated R.quadRows)ᗮ) : R.NoSquares (R.part E j) :=
  R.no_squares j (R.part_positive E j) (R.part_dominated E j) ho

end Subthree.Run
