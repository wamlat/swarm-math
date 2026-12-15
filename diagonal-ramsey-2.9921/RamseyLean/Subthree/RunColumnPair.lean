import Subthree.CoarseBlockPair

/-! Combine the two actual pair bounds, allowing zero limiting mass of the ancestor. -/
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
  {y : ∀ i, R.Row i → Vec (R.quadIndex i)}
open Localize (productRows product_kernel)
variable {T : Event R.Row}
variable {δ : ℝ} {L : ℕ → Level R.Row}

variable {D H : Level R.Row}
variable (h : H.Finer D) (B : R.CellCharts Z j y δ H i)

def BlockPair (p : ℕ) (b : ℝ) :=
  ∀ a, pairMoment (R.columnWeights j i) (R.pwr i) (linBlock h B a) p ≤ b ∧
    pairMoment (R.columnWeights j i) (R.pwr i) (quadBlock h B a) p ≤ b

theorem block_bound {p : ℕ} {c d : ℝ}
    (hl : ∀ a : D.Label, 0 < prob R.rowWeights (D.event a) →
      rawPair j (R.pieceVectors Z j) (D.event a) p i ≤ c)
    (hq : ∀ a : D.Label, 0 < prob R.rowWeights (D.event a) →
      rawPair j (tensorRows y y) (D.event a) p i ≤ d)
    (hc : ((1/√δ)^2)^(4*p)*c ≤ b) (hd : ((1/√δ*(1/√δ))^2)^(4*p)*d ≤ b)
    (hb : 1 ≤ b) : BlockPair h B p b := by
  intro a
  by_cases hp : 0 < prob R.rowWeights (D.event (parent h a))
  · let ρ := (finiteSplit R.rowWeights D i).part (parent h a)
    have hw := coeffWeight_mem h B a
    constructor
    · apply (scale_pair _ _ _ _ hw).trans
      apply (B.lin_pair _ ρ _ a p).trans
      exact (mul_le_mul_of_nonneg_left (hl _ hp) (by positivity)).trans hc
    apply (scale_pair _ _ _ _ hw).trans
    apply (B.quad_pair _ ρ _ a p).trans
    exact (mul_le_mul_of_nonneg_left (hq _ hp) (by positivity)).trans hd
  have he (v) : coeffWeight h B a v = 0 := ite_eq_right hp
  have h₁ : linBlock h B a = fun _ => 0 := funext fun v => by rw [linBlock,he,zero_smul]
  have h₂ : quadBlock h B a = fun _ => 0 := funext fun v => by rw [quadBlock,he,zero_smul]
  rw [h₁,h₂]
  exact ⟨(zero_pair _ _ _ _).trans hb,(zero_pair _ _ _ _).trans hb⟩

end Subthree.Run
