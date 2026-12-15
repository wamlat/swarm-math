import Subthree.CountIntensity

/-! The mark function of a finite approximation has finite first and second moments and vanishes off its prefix. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable [∀ i, DecidableEq (W i)] {J : ℕ → Type} [∀ i, Fintype (J i)]
  [∀ i, DecidableEq (J i)] {Q : Partition W n}
variable {D : Series μ n} {Λ : Measure Space}
  {Ω : Type} [MeasurableSpace Ω] {V : Paths Ω} {P : Measure Ω}

def Coordinates (Λ : Measure Space) :=
  ∀ r, Integrable (coord r) Λ ∧ Integrable (fun y => coord r y ^ 2) Λ

lemma Coordinates.lp (h : Coordinates Λ) (r : ℕ) : MemLp (coord r) 2 Λ :=
  (memLp_two_iff_integrable_sq (coord_meas r).aestronglyMeasurable).mpr (h r).2

lemma Series.value_zero (D : Series μ n) (m : ℕ) (j : Bool) (y : Space)
    (hy : y ∉ visible (D.depth m j)) : D.value m j y = 0 := by
  apply sum_eq_zero
  intro a _
  rw [coord_zero _ (fun h => hy (visible_mono (D.loc_le m j a) h)),mul_zero]

lemma Series.support (D : Series μ n) (h : Coordinates Λ) (m : ℕ) (j : Bool) :
    Supported Λ (D.depth m j) (D.value m j) := by
  refine ⟨D.value_meas m j,D.value_zero m j,?_,?_⟩
  · exact integrable_finsetSum _ fun a _ => (h (D.loc m j a)).1.const_mul _
  exact memLp_finsetSum _ fun a _ => (h.lp (D.loc m j a)).const_mul _

lemma Series.integral (D : Series μ n) (h : Coordinates Λ) (m : ℕ) (j : Bool) :
    ∫ y, D.value m j y ∂Λ =
      ∑ a, (D.batch m j).c a * ∫ y, coord (D.loc m j a) y ∂Λ := by
  unfold value
  rw [integral_finsetSum _ (fun a _ => (h (D.loc m j a)).1.const_mul _)]
  exact sum_congr rfl fun _ _ => integral_const_mul _ _

end Subthree.Frob.Prefix
