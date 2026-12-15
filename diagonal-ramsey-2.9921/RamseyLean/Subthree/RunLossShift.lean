import Subthree.RunMarkSplit

/-! Control the constant term by the expected number of matches and charge the comparison to an arbitrarily late threshold. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} {R : Run P}
open MeasureTheory Cells Loeb
open Tensor.Rooted
open scoped ENNReal Classical
attribute [local instance] row_exists
variable {G : Bool → R.Scores} {m : Ramsey.Mode} {i n : ℕ} {M : ℝ}
  {p : ℕ → Level R.Row} {L : Level R.Row}
open Approximation
variable {E F Z : Projector R.Row}
open ProbabilityTheory Compare
variable {d : JointSample R}
open Frob.Prefix
variable {D : Series R.rowWeights R.pwr} {V : Paths d.Ω}
open Labels
variable {A : ℕ → Type} [∀ i, Fintype (A i)] {T S : Lists R.Row A R.pwr}
  {b : Bool → Prefix.Space → ℝ} {j : Bool}
variable {a b : ∀ i, A i → Finset (R.Col i)}
  {K : ∀ i, A i → R.Row i → R.Row i → ℝ}
variable {X Y : ℕ → R.Positions A} {H : R.Positions A}
variable {B : Prefix.Input R.rowWeights R.pwr} {q t : ℕ}
variable (C : CountChoice R E)

def CountChoice.massCap (q : ℕ) :=
  momentCap (C.sideList q true).k 1 (C.sideList q false).C

lemma CountChoice.mass_bound (q : ℕ) :
    ∀ᶠ i in U, C.sumMean q (fun _ _ _ _ => 1) i ≤ C.massCap q := by
  filter_upwards [Lists.count_moments (C.sideList q true) (C.sideList q false) rfl 1]
    with i hi
  rw [sumMean,hitMean,onHits_plain]
  simpa only [mul_one,pow_one,Lists.matchKernel] using! hi

def CountChoice.absoluteLoss (q k m : ℕ) (j : Bool) :=
  C.sumMean q (fun i l w v => |C.removal q k j i l w v - C.localValue q m j i l w v|)

def CountChoice.stepLoss (q k n : ℕ) (j : Bool) :=
  C.sumMean q (fun i l w v => (C.removal q k j i l w v - C.removal q n j i l w v)^2)

theorem CountChoice.shift (q k m n : ℕ) (j : Bool) {t : ℝ} (ht : t ≤ 1) :
    ∀ᶠ i in U, t * C.absoluteLoss q k m j i ≤
      t^2 * C.massCap q + C.stepLoss q k n j i +
      2 * C.testMean q (fun i l w v => C.removal q n j i l w v - C.localValue q m j i l w v)
        (C.difference q k m j) i := by
  filter_upwards [C.removal_bound q k j,C.mass_bound q,
    (C.sideList q true).valid,(C.sideList q false).valid] with i hi hm hu hv
  exact (onHits_shift (R.rowWeights i) hu.nonneg hv.nonneg
    (C.removal q n j i) (C.localValue q m j i) hi ht).trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hm (sq_nonneg _)) le_rfl) le_rfl)

end Subthree.Run
