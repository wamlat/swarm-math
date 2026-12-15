import Subthree.RunPathProcess

/-! The Poisson mass shift with all repeated selections accounted for by a falling factorial. -/
noncomputable section
namespace Subthree.Poisson
open Real Filter Finset MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω A J : Type} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω} {N : A → Ω → ℕ}
open ProbabilityTheory
variable {M : J → Ω → ℕ} {b : ℝ}

lemma point_poisson (hb : 0 ≤ b) (n : ℕ) :
    ENNReal.ofReal (pointWeight b n) = Ramsey.poisson b n := by
  rw [pointWeight,Ramsey.poisson,ENNReal.ofReal_mul (exp_pos _).le,
    ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_pow hb,
    ENNReal.ofReal_natCast,mul_div_assoc]

def weight (d v : J → ℕ) : ℝ≥0∞ := ∏ j, ((v j).descFactorial (d j):ℝ≥0∞)

def means (μ : Measure Ω) (M : J → Ω → ℕ) (d : J → ℕ) :=
  ∏ j, ENNReal.ofReal (meanCount μ M j) ^ d j

theorem factorials.shift [IsFiniteMeasure μ] (h : factorials μ M)
    (hm : ∀ j, Measurable (M j)) (d v : J → ℕ) :
    (μ.map (fun ω j => M j ω)) {v+d} * weight d (v+d) =
      means μ M d * (μ.map (fun ω j => M j ω)) {v} := by
  rw [h.vector hm,h.vector hm,weight,means,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  rw [Pi.add_apply,point_poisson (meanCount_pos ..),point_poisson (meanCount_pos ..),
    Ramsey.poisson_shift]

lemma weight_range {d v : J → ℕ} (h : weight d v ≠ 0) :
    v ∈ Set.range (fun w : J → ℕ => w+d) := by
  have he (j : J) : d j ≤ v j := by
    by_contra! hj
    apply h
    exact prod_eq_zero (mem_univ j)
      (by rw [Nat.descFactorial_eq_zero_iff_lt.mpr hj,Nat.cast_zero])
  exact ⟨v-d,funext fun j => Nat.sub_add_cancel (he j)⟩

end Subthree.Poisson
