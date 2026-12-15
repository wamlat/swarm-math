import Subthree.RunDeletionApprox

/-! Deletion prices in the exact model normalization, including a zero weight on the inactive color. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)
open Residual Residual.Pivot Tensor
open _root_.Matrix
variable {R} {j : Bool} {S : R.Scores}
open Observe Cells
variable {k : ℕ}
variable {T : R.Scores} {b c d M : ℝ}
  {A : R.Factor true} {B : R.Factor false}
  {v : ∀ i, R.Tuple k i} {K : R.Scores}
  {σ : ∀ i, Weights (R.Tuple k i)} {D t : ℝ}
open Averaging
variable {H : ∀ k i, R.Tuple k i → Prop}

variable {q : Option Bool} {m : Ramsey.Mode} {G : Bool → R.Scores}

open Approximation
variable {L : Filter ℕ}

open MeasureTheory
open scoped ENNReal
variable {X Ω Y : Type} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Y]
  {C : Ramsey.Codes X} {ρ : Measure X} {p : X → Measure Ω}
  {a : Ramsey.Model Ω Y} {r : Ramsey.Ratio}

variable {Λ : X → Measure Y} {w : Ramsey.Model.Lists Ω Y} {W : ℕ → Set Y}
  {l : ℕ} {F : ℝ}


def deletedPrice (R : Run P) (j : Bool) (t : ℝ) :=
  R.edgePrice j * exp (weightPrice s (!j) * Subthree.J (R.limitingDen (!j)) t)

lemma edgePrice_pos (R : Run P) (j : Bool) : 0 < R.edgePrice j := by
  unfold edgePrice
  split <;> exact exp_pos _

lemma deletedPrice_pos (R : Run P) (j : Bool) (t : ℝ) : 0 < R.deletedPrice j t :=
  mul_pos (R.edgePrice_pos j) (exp_pos _)

def Deletions (R : Run P) :=
  ∀ (j : Bool) (r : Ramsey.Ratio) (F : ℝ), 1 ≤ F →
    R.DeletionPrice j r.val F (R.deletedPrice j r.val)

lemma ModelPrices.deleted (h : R.ModelPrices a) (j : Bool) (t : ℝ) :
    a.cost (.deleted j t) = R.deletedPrice j t := by
  rw [Ramsey.Model.cost,h.D,h.μ,h.J]
  rfl

lemma ratio_bounds (r : Ramsey.Ratio) : (r.val:ℝ) ∈ Set.Icc (0:ℝ) 1 := by
  exact ⟨by exact_mod_cast r.property.1,by exact_mod_cast r.property.2.le⟩

theorem Deletions.approx (h : R.Deletions) (hc : R.ModelPrices a)
    (hl : R.DeletedLimit G j r.val F b c) (hf : 1 ≤ F) :
    Along (R.graph G) (.deleted j r.val) F (a.cost (.deleted j r.val)) b c 0 U := by
  rw [hc.deleted]
  exact hl.along (h j r F hf) (ratio_bounds r) hf (R.deletedPrice_pos j _).le

end Subthree.Run
