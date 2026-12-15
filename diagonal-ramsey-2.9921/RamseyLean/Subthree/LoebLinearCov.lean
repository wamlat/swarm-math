import Subthree.LoebNormalFamily

/-! Bilinearity of second moments for finite coordinate blocks. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J K : Type} {H : J → Ω → ℝ} {G : K → Ω → ℝ}
  [Fintype A] [Fintype B] {s : A → J} {t : B → J}

lemma linear_cov_left {Y : Ω → ℝ} (hh : ∀ i, MemLp (H i) 2 ν) (hy : MemLp Y 2 ν)
    (c : A → ℝ) (s : A → J) :
    (∫ ω, linear c s H ω * Y ω ∂ν) = ∑ i, c i * ∫ ω, H (s i) ω * Y ω ∂ν := by
  simp only [linear,sum_mul,mul_assoc]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · exact fun i _ => ((hh (s i)).integrable_mul hy).const_mul _

lemma linear_cov (h : Family ν H) (c : A → ℝ) (s : A → J) (d : B → ℝ) (t : B → J) :
    (∫ ω, linear c s H ω * linear d t H ω ∂ν) =
      ∑ i, c i * ∑ k, d k * ∫ ω, H (s i) ω * H (t k) ω ∂ν := by
  rw [linear_cov_left h.lp (h.linear_lp d t)]
  refine sum_congr rfl fun i _ => congrArg (c i * ·) ?_
  simp_rw [mul_comm (H (s i) _)]
  exact linear_cov_left h.lp (h.lp (s i)) d t

theorem Family.indep_blocks [IsProbabilityMeasure ν] (h : Family ν H)
    (hz : ∀ i k, (∫ ω, H (s i) ω * H (t k) ω ∂ν) = 0) :
    IndepFun (block H s) (block H t) ν := by
  apply Loeb.indep_blocks h.meas h.meas s t
  intro c d
  apply (h.two_forms c s d t).independent (linear_meas h.meas c s) (linear_meas h.meas d t)
    (h.linear_lp c s) (h.linear_lp d t)
  rw [linear_cov h]
  simp [hz]

end Subthree.Frob.Loeb
