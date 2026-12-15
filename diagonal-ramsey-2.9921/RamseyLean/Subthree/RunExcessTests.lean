import Subthree.RunProjectionTests

/-! Testing the entropy against all row weights in the unit interval is equivalent to the positive excess estimate. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Residual Residual.Pivot Residual.Retain Tensor
open _root_.Matrix
variable {s : Setting} {P : Plan s} {R : Run P}
variable {i m : ℕ} {j : Bool} {b t ε : ℝ} {S : R.Scores} {C : ℕ → ℝ}

def Trial.priceTest (q : R.Trial i) (j : Bool) (b : ℝ) (w : R.Row i → ℝ) :=
  (R.rowWeights i).mean fun v =>
    w v * (Pivot.rowCost (R.columnWeights j i) (q.g v) - b)

lemma Trial.price_le (q : R.Trial i) (j : Bool) (b : ℝ) {w : R.Row i → ℝ}
    (hw : ∀ v, w v ∈ Set.Icc (0:ℝ) 1) : q.priceTest j b w ≤ q.excess j b := by
  apply (R.rowWeights i).mean_mono
  intro v
  have h (x : ℝ) : w v * x ≤ max x 0 :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (hw v).1).trans
      (mul_le_of_le_one_left (le_max_right _ _) (hw v).2)
  exact h _

lemma Trial.price_iff (q : R.Trial i) :
    q.excess j b ≤ ε ↔ ∀ w : R.Row i → ℝ,
      (∀ v, w v ∈ Set.Icc (0:ℝ) 1) → q.priceTest j b w ≤ ε := by
  refine ⟨fun h _ hw => (q.price_le j b hw).trans h,fun h => ?_⟩
  let f := fun v => Pivot.rowCost (R.columnWeights j i) (q.g v) - b
  apply le_trans _ (h (fun v => Sampling.hit (0 < f v)) (fun _ => Sampling.hit_mem _))
  apply (R.rowWeights i).mean_mono
  intro v
  change max (f v) 0 ≤ Sampling.hit (0 < f v) * f v
  rcases lt_or_ge 0 (f v) with hv|hv
  · rw [max_eq_left hv.le,Sampling.hit_one hv,one_mul]
  rw [max_eq_right hv,Sampling.hit_zero (not_lt.mpr hv),zero_mul]

end Subthree.Run
