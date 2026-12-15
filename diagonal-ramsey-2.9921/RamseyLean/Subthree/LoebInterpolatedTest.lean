import Subthree.LoebMinorExpansion

/-! Differentiate the finite test on the interval using only the determinant coefficients. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {H : J → Ω → ℝ}
  {P : J → ExpSum} {t z : J → ℝ} {s : Finset J}
variable {X : ℝ → J → Ω → ℝ} {d : Finset J → ℝ → ℝ} {u : ℝ}

def interpolated (P : J → ExpSum) (d : Finset J → ℝ → ℝ) (u : ℝ) :=
  ∑ r, massAt P r * invRoot (denominator d (rates P r) u)

def slopeSum (P : J → ExpSum) (ν : Measure Ω) (H : J → Ω → ℝ)
    (d : Finset J → ℝ → ℝ) (u : ℝ) :=
  ∑ r, massAt P r * (-denomSlope d (rates P r) u / 2 * laplaceSq ν H (rates P r) ^ 3)

theorem Interpolates.test_eq [IsFiniteMeasure ν] (h : Interpolates ν X d)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (P : J → ExpSum) :
    interpolated P d u = ∫ ω, boxTest P (X u) ω ∂ν := by
  rw [test_expansion P (h.meas u hu)]
  exact sum_congr rfl fun r _ => congrArg (massAt P r * ·) (h.value hu (rate_nonneg P r)).2

theorem Interpolates.test_deriv (h : Interpolates ν X d) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (P : J → ExpSum) :
    HasDerivAt (interpolated P d) (slopeSum P ν (X u) d u) u := by
  apply HasDerivAt.fun_sum
    (A := fun r v => massAt P r * invRoot (denominator d (rates P r) v))
  intro r _
  obtain ⟨hp,he⟩ := h.value hu (rate_nonneg P r)
  rw [← he]
  exact (invRoot_deriv (h.denom_deriv _ u) hp).const_mul _

end Subthree.Frob.Loeb
