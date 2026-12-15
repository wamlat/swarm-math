import Subthree.LoebSquareLaplace

/-! Integrating one more independent copy preserves the sign of the rate insertion, for any number of copies. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {H : J → Ω → ℝ}
  {P : J → ExpSum} {t z : J → ℝ} {s : Finset J}

variable [IsFiniteMeasure ν]

lemma laplace_shift (P : J → ExpSum) (hh : ∀ j, Measurable (H j))
    (c : GridPoint P → ℝ) (z : J → ℝ) :
    (∑ r, c r * laplaceSq ν H (rates P r) * decay (rates P r) z) =
      ∫ ω, ∑ r, c r * decay (rates P r) (z + squared H ω) ∂ν := by
  simp_rw [decay_sum,← mul_assoc]
  rw [integral_finsetSum _ (fun r _ => (decay_integrable hh (rate_nonneg P r)).const_mul _)]
  refine sum_congr rfl fun r _ => ?_
  rw [integral_const_mul,laplaceSq,mul_right_comm]

theorem insertion_power (hp : ∀ j, (P j).Good) (hh : ∀ j, Measurable (H j))
    (s : Finset J) (n : ℕ) (hz : 0 ≤ z) :
    0 ≤ ∑ r, massAt P r * rateProd s (rates P r) *
      laplaceSq ν H (rates P r) ^ n * decay (rates P r) z := by
  induction n generalizing z with
  | zero =>
    simp only [pow_zero,mul_one]
    exact inserted_sum hp s hz
  | succ n ih =>
    simp_rw [pow_succ,← mul_assoc]
    rw [laplace_shift P hh (fun r => massAt P r * rateProd s (rates P r) *
      laplaceSq ν H (rates P r) ^ n)]
    exact integral_nonneg fun ω => ih (add_nonneg hz (squared_nonneg H ω))

theorem insertion_cube (hp : ∀ j, (P j).Good) (hh : ∀ j, Measurable (H j))
    (s : Finset J) :
    0 ≤ ∑ r, massAt P r * rateProd s (rates P r) * laplaceSq ν H (rates P r) ^ 3 := by
  have h := insertion_power (ν := ν) hp hh s 3 (le_refl (0 : J → ℝ))
  simpa [decay] using h

end Subthree.Frob.Loeb
