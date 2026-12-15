import Subthree.LoebGaussianMix

/-! The mixed covariance is the original one times the dot product of the two mixing directions. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {X Y : Ω → ℝ} {J : Type} {H : J → Ω → ℝ}

variable [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
lemma covariance_sum {U V : Ω → ℝ} (hx : MemLp X 2 ν) (hy : MemLp Y 2 ν)
    (hu : MemLp U 2 ν) (hv : MemLp V 2 ν) :
    (∫ ω, (X ω + Y ω) * (U ω + V ω) ∂ν) =
      (∫ ω, X ω * U ω ∂ν) + (∫ ω, Y ω * U ω ∂ν) +
      ((∫ ω, X ω * V ω ∂ν) + ∫ ω, Y ω * V ω ∂ν) := by
  simp_rw [mul_add,add_mul]
  have a := hx.integrable_mul hu
  have b := hy.integrable_mul hu
  have c := hx.integrable_mul hv
  have d := hy.integrable_mul hv
  rw [integral_add (f := fun ω => X ω * U ω + Y ω * U ω)
    (g := fun ω => X ω * V ω + Y ω * V ω) (a.add b) (c.add d)]
  exact congrArg₂ (· + ·) (integral_add a b) (integral_add c d)

theorem Family.cov_mix (h : Family ν H) (a b : J → ℝ) (i j : J) :
    (∫ ω, Loeb.mix H a b i ω * Loeb.mix H a b j ω ∂ν.prod ν) =
      (a i * a j + b i * b j) * ∫ ω, H i ω * H j ω ∂ν := by
  unfold Loeb.mix
  rw [covariance_sum ((h.lp i).comp_fst ν |>.const_mul (a i))
    ((h.lp i).comp_snd ν |>.const_mul (b i))
    ((h.lp j).comp_fst ν |>.const_mul (a j)) ((h.lp j).comp_snd ν |>.const_mul (b j))]
  have he (c d : ℝ) (v w : Ω × Ω → ℝ) :
      (∫ ω, c * v ω * (d * w ω) ∂ν.prod ν) = c * d * ∫ ω, v ω * w ω ∂ν.prod ν := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun _ => mul_mul_mul_comm _ _ _ _
  simp only [he]
  rw [integral_fun_fst (fun w => H i w * H j w),integral_fun_snd (fun w => H i w * H j w),
    probReal_univ,one_smul,integral_prod_mul]
  have hc (w : Ω × Ω) : H i w.2 * H j w.1 = H j w.1 * H i w.2 := mul_comm _ _
  simp_rw [hc]
  rw [integral_prod_mul,h.mean,h.mean]
  ring

end Subthree.Frob.Loeb
