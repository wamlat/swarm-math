import Subthree.BiasEncoding

/-! The factorial moment identities give all exponential moments of the coded array. A positive code is nonnegative. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N Z X Y : Ω → ℝ}
  {r n m : ℕ} {v t u : ℝ}
variable {C : ℕ → ℕ → ℝ}
variable {A B J K : Type} [Fintype A] [Fintype B]
open Poisson
variable {H : J → Ω → ℝ} {D : K → Ω → ℕ} {s : A → J}
  {S : Finset K} {c : ↥S → ℝ} {d : A → ℝ}

def packed (S : Finset K) (c : ↥S → ℝ) (D : K → Ω → ℕ) (ω : Ω) :=
  code c (Poisson.project S (state D ω))

lemma packed_entire (h : FactorialLaw ν D) (S : Finset K) (c : ↥S → ℝ) :
    Entire ν (packed S c D) := by
  refine ⟨(measurable_of_countable (code c)).comp ((Poisson.project_meas S).comp h.state_meas),fun t => ?_⟩
  simpa only [packed,code,Poisson.project,state,mul_sum,← mul_assoc] using!
    ((h.mixed S).laplace (fun i => t*c i)).1

omit [MeasurableSpace Ω] in
lemma packed_nonneg (hc : ∀ i, 0 < c i) (D : K → Ω → ℕ) (ω : Ω) :
    0 ≤ packed S c D ω :=
  sum_nonneg fun _ _ => mul_nonneg (hc _).le (Nat.cast_nonneg _)

lemma normal_entire (hz : Normal ν Z) (hm : Measurable Z) : Entire ν Z := by
  refine ⟨hm,fun t => ?_⟩
  by_contra hh
  exact (exp_pos _).ne' ((hz.mgf_formula hm t).symm.trans (mgf_undef hh))

theorem pair_law (h : FactorialLaw ν D) (hh : Family ν H) (hc : ∀ i, 0 < c i)
    (s : A → J) (d : A → ℝ) :
    PairLaw ν (packed S c D) (linear d s H) (∫ ω, linear d s H ω ^ 2 ∂ν) :=
  ⟨packed_entire h S c,normal_entire (hh.projection d s) (linear_meas hh.meas d s),
    packed_nonneg hc D,integral_nonneg fun _ => sq_nonneg _,
    (hh.projection d s).mgf_formula (linear_meas hh.meas d s)⟩

end Subthree.Frob.Loeb.Bias
