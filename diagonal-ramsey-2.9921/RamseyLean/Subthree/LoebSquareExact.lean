import Subthree.LoebSquareFit

/-! The centred sum of squares realizes all quadratic pairings on the entire finite block. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {X : Ω → ℝ} {a b t x V : ℝ} {c : ℕ → ℝ}
variable [IsProbabilityMeasure ν] {F : ℕ → Ω → ℝ} {q : ℝ}
variable {Y : Ω → ℝ} {H : J → Ω → ℝ}
open _root_.Matrix
variable {M N : Matrix J J ℝ} {Q : Ω → ℝ}

omit [IsProbabilityMeasure ν] in
lemma centered_expand (h : Family ν H) (ω : Ω) :
    centeredSquares ν H ω = ∑ i, (H i ω ^ 2 - second ν (H i)) := by
  unfold centeredSquares squareSum
  rw [integral_finsetSum _ fun i _ => (h.lp i).integrable_sq,sum_sub_distrib]
  rfl

theorem rotated_wick (h : Family ν H) (M : Matrix J J ℝ) (c : J → ℝ) :
    (∫ ω, centeredSquares ν (rotated H M) ω * linear c id H ω ^ 2 ∂ν) =
      ∑ i, 2 * (∫ ω, rotated H M i ω * linear c id H ω ∂ν)^2 := by
  have hr := h.rotated M
  have ml := linear_meas h.meas c id
  have hl := h.linear_lp c id
  have sl := (h.projection c id).sq_lp ml hl
  simp_rw [centered_expand hr,sum_mul]
  rw [integral_finsetSum]
  · exact sum_congr rfl fun i _ => (h.two_forms (fun j => M j i) id c id).wick
      (hr.meas i) ml (hr.lp i) hl
  exact fun i _ => ((hr.coordinate i).center_lp (hr.meas i) (hr.lp i)).integrable_mul sl

theorem square_exact (h : Family ν H) (hq : MemLp Q 2 ν) (hp : SquareTests ν H Q) :
    ∃ M : Matrix J J ℝ, ∀ c : J → ℝ,
      (∫ ω, (centeredSquares ν (rotated H M) ω - Q ω) * linear c id H ω ^ 2 ∂ν) = 0 := by
  obtain ⟨M,hm⟩ := square_fit h hq hp
  have hs := (Classical.choice (h.rotated M).finite_atoms).lp
  refine ⟨M,fun c => ?_⟩
  have hl := (h.projection c id).sq_lp (linear_meas h.meas c id) (h.linear_lp c id)
  simp_rw [sub_mul]
  rw [integral_sub (f := fun ω => centeredSquares ν (rotated H M) ω * linear c id H ω ^ 2)
    (g := fun ω => Q ω * linear c id H ω ^ 2) (hs.integrable_mul hl) (hq.integrable_mul hl),
    rotated_wick h,hm,sub_self]

end Subthree.Frob.Loeb
