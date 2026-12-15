import Subthree.RetentionStandardLimit

/-! Joint conditional Gaussian moments of both standardized blocks in a graph run, at every order on one hierarchy. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Residual Residual.Pivot Residual.Retain Tensor
open _root_.Matrix
variable {s : Setting} {P : Plan s} {R : Run P}
variable {i m : ℕ} {j : Bool} {b t ε : ℝ} {S : R.Scores} {C : ℕ → ℝ}

open Cells
variable {E F Z : Projector R.Row}
variable {I : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {y : ∀ i, R.Row i → Vec (I i)}

theorem ThreePieces.standardized_partitions (h : R.ThreePieces E F Z) (j : Bool)
    (hy : Quad.Family R.rowWeights R.pwr y) (P₀ : Level R.Row) :
    ∃ L : ℕ → Level R.Row, (∀ l, (L l).Finer P₀) ∧
      (∀ {k l}, k ≤ l → (L l).Finer (L k)) ∧
      ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A], ∀ δ : ℝ, 0 < δ →
      Standard A R.rowWeights y (R.pieceVectors Z j) R.pwr δ L := by
  obtain ⟨L,hp,hn,hg⟩ := h.joint_moments j hy P₀
  obtain ⟨k,B,hb⟩ := hy
  refine ⟨L,hp,hn,?_⟩
  intro A _ _ _ δ hd
  exact standardized (hg A) (hb.mono fun _ hi => hi.length)
    ((h.regime j).prior.mono fun _ hi => hi.size) hd

end Subthree.Run
