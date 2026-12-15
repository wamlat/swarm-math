import Subthree.SamplingLogProduct

/-! The column entropy estimate of Section 39, uniform in the selected law and valid separately in both colors. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def columnEntropy (i : ℕ) (l : Bool) (x : Outcome R i) :=
  (R.columnWeights l i).mean fun y => Ent.xlog (d.column i l x y)

lemma entropy_sum (i : ℕ) (l : Bool) (x : Outcome R i) :
    d.A i x * d.columnEntropy i l x = ∑ r, d.colLog i l r x := by
  have he (y : R.Col i) : Ent.xlog (d.column i l x y) =
      ∑ r, d.column i l x y * log (d.H i l (pick x r) y) :=
    xlog_product _ (d.mask_cases i l y) (fun r => d.H i l (pick x r) y)
  simp only [columnEntropy,he,Labels.mean_fin,mul_sum,colLog]

theorem column_entropy (l : Bool) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law →
      |(experiment law).mean (fun x => d.A i x * d.columnEntropy i l x) -
        rounds (R.pwr i) * (d.barM i * d.pivotJ l)| ≤ rounds (R.pwr i) * ε := by
  filter_upwards [d.colLog_mean l he] with i h law hl
  simp only [d.entropy_sum,Labels.mean_fin]
  exact close_sum (f := fun r => (experiment law).mean (d.colLog i l r)) (h law hl)


end DeletionWitness

end Subthree.Run
