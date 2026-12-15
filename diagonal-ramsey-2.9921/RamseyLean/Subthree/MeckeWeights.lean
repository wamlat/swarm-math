import Subthree.MeckeProjections

/-! Adding coordinates of order zero does not change the density or the product of means. -/
noncomputable section
namespace Subthree.Poisson
open Real Filter Finset MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω A J : Type} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω} {N : A → Ω → ℕ}
open ProbabilityTheory
variable {M : J → Ω → ℕ} {b : ℝ}
variable {S T : Finset A} {d : A → ℕ}

def density (S : Finset A) (d v : A → ℕ) : ℝ≥0∞ :=
  ∏ a ∈ S, ((v a).descFactorial (d a):ℝ≥0∞)

def factor (μ : Measure Ω) (N : A → Ω → ℕ) (S : Finset A) (d : A → ℕ) : ℝ≥0∞ :=
  ∏ a ∈ S, ENNReal.ofReal (meanCount μ N a) ^ d a

def state (N : A → Ω → ℕ) (ω : Ω) (a : A) := N a ω

lemma FactorialLaw.state_meas (h : FactorialLaw μ N) : Measurable (state N) :=
  Measurable.of_eval h.meas

lemma density_meas (S : Finset A) (d : A → ℕ) : Measurable (density S d) := by
  have he : density S d = weight (project S d) ∘ project S :=
    funext fun v => (prod_coe_sort S (fun a => ((v a).descFactorial (d a):ℝ≥0∞))).symm
  rw [he]
  exact (measurable_of_countable _).comp (project_meas S)

lemma density_eq (h : S ⊆ T) (hd : ∀ a ∉ S, d a = 0) (v : A → ℕ) :
    density S d v = weight (project T d) (project T v) := by
  rw [density,prod_subset h (fun a _ ha => by simp [hd a ha])]
  exact (prod_coe_sort T (fun a => ((v a).descFactorial (d a):ℝ≥0∞))).symm

lemma factor_eq (h : S ⊆ T) (hd : ∀ a ∉ S, d a = 0) :
    factor μ N S d = means μ (fun a : ↥T => N a.val) (project T d) := by
  rw [factor,prod_subset h (fun a _ ha => by simp [hd a ha])]
  exact (prod_coe_sort T (fun a => ENNReal.ofReal (meanCount μ N a) ^ d a)).symm

lemma factor_finite (μ : Measure Ω) (N : A → Ω → ℕ) (S : Finset A) (d : A → ℕ) :
    factor μ N S d ≠ ⊤ :=
  ENNReal.prod_ne_top fun _ _ => ENNReal.pow_ne_top ENNReal.ofReal_ne_top

end Subthree.Poisson
