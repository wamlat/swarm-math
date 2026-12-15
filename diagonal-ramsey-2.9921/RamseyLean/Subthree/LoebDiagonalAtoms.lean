import Subthree.LoebSquareCross

/-! Variance and exponential transform of a finite centred Gaussian sum of squares in diagonal coordinates. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {X Y : Ω → ℝ} {J : Type} {H : J → Ω → ℝ}
variable [IsProbabilityMeasure ν] {d : J → ℝ} {t : ℝ}

variable [Fintype J]

def centeredSum (H : J → Ω → ℝ) (d : J → ℝ) (ω : Ω) := ∑ i, fluctuation H d i ω

variable (h : DiagonalFamily ν H d)
include h

omit [IsProbabilityMeasure ν] in
theorem DiagonalFamily.sum_lp : MemLp (centeredSum H d) 2 ν :=
  memLp_finsetSum _ (f := fluctuation H d) fun i _ => h.fluctuation_lp i

theorem DiagonalFamily.sum_zero : (∫ ω, centeredSum H d ω ∂ν) = 0 := by
  unfold centeredSum
  rw [integral_finsetSum _ fun i _ => (h.fluctuation_lp i).integrable (by norm_num)]
  exact sum_eq_zero fun i _ => h.fluctuation_zero i

theorem DiagonalFamily.sum_var :
    (∫ ω, (centeredSum H d ω)^2 ∂ν) = ∑ i, (2*d i)^2/2 := by
  unfold centeredSum
  rw [orthogonal_variance h.fluctuation_lp (fun _ _ hne => h.orthogonal hne)]
  exact sum_congr rfl fun i _ => (h.coordinate i).atom_second (h.meas i) (h.variance i)

theorem DiagonalFamily.sum_mgf (ht : ∀ i, 2*d i*t < 1) :
    (∫ ω, exp (t * centeredSum H d ω) ∂ν) = exp (∑ i, Marginal.atom (2*d i) t) := by
  let f (i : J) (x : ℝ) := exp (t * (x^2 - d i))
  have he (ω) : exp (t * centeredSum H d ω) = ∏ i, f i (H i ω) := by
    rw [centeredSum,mul_sum,Real.exp_sum]
    rfl
  simp_rw [he]
  rw [h.product h.off (f := f) (fun i => by unfold f; fun_prop),Real.exp_sum]
  exact prod_congr rfl fun i _ => (h.coordinate i).atom (h.meas i) (h.variance i) (ht i)

end Subthree.Frob.Loeb
