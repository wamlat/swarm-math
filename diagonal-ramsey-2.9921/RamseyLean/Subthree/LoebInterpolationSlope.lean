import Subthree.LoebInterpolatedTest

/-! After exchanging the finite sums, each minor contributes its nonpositive derivative times the negative of a nonnegative integral. -/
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

lemma slope_exchange (P : J → ExpSum) (ν : Measure Ω) (H : J → Ω → ℝ)
    (d : Finset J → ℝ → ℝ) (u : ℝ) :
    slopeSum P ν H d u = ∑ s, (-deriv (d s) u / 2) *
      ∑ r, massAt P r * rateProd s (rates P r) * laplaceSq ν H (rates P r) ^ 3 := by
  unfold slopeSum denomSlope
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [← sum_neg_distrib,sum_div,sum_mul,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  ring

theorem Interpolates.slope_nonneg [IsFiniteMeasure ν] (h : Interpolates ν X d)
    (hp : ∀ j, (P j).Good) (hu : u ∈ interior (Set.Icc (0:ℝ) 1)) :
    0 ≤ slopeSum P ν (X u) d u := by
  rw [slope_exchange]
  exact sum_nonneg fun s _ => mul_nonneg
    (div_nonneg (neg_nonneg.mpr (h.sign s hu)) (by norm_num))
    (insertion_cube hp (h.meas u (interior_subset hu)) s)

theorem Interpolates.monotone [IsFiniteMeasure ν] (h : Interpolates ν X d)
    (hp : ∀ j, (P j).Good) : MonotoneOn (interpolated P d) (Set.Icc (0:ℝ) 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun _ hu => (h.test_deriv hu P).continuousAt.continuousWithinAt
  · exact fun _ hu => (h.test_deriv (interior_subset hu) P).differentiableAt.differentiableWithinAt
  intro u hu
  rw [(h.test_deriv (interior_subset hu) P).deriv]
  exact h.slope_nonneg hp hu

end Subthree.Frob.Loeb
