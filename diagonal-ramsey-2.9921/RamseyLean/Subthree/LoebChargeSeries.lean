import Subthree.LoebEncodeAtoms

/-! Square summability of every bounded row, and convergence of its ordered sizes to zero. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {X : Ω → ℝ} {a b t x V : ℝ} {c : ℕ → ℝ}

lemma AtomBound.energy (h : AtomBound V c) : Summable (fun i => charge (c i)) :=
  summable_of_sum_le (fun _ => charge_nn _) h.bound

lemma AtomBound.total (h : AtomBound V c) : ∑' i, charge (c i) ≤ V :=
  Real.tsum_le_of_sum_le (fun _ => charge_nn _) h.bound

lemma AtomBound.item (h : AtomBound V c) (i : ℕ) : charge (c i) ≤ V := by
  simpa using h.bound {i}

lemma AtomBound.positive (h : AtomBound V c) : 0 ≤ V :=
  (charge_nn _).trans (h.item 0)

lemma AtomBound.size (h : AtomBound V c) (i : ℕ) : |c i| ≤ 2*V + 1 := by
  have hi := h.item i
  unfold charge at hi
  rw [abs_of_nonneg (h.nonneg i)]
  nlinarith [sq_nonneg (c i - 1)]

lemma AtomBound.small (h : AtomBound V c) : Tendsto c atTop (𝓝 0) := by
  have he (n : ℕ) : √(2*charge (c n)) = c n := by
    rw [charge,mul_div_cancel₀ _ (by norm_num),sqrt_sq (h.nonneg _)]
  have ht := (h.energy.tendsto_atTop_zero.const_mul 2).sqrt
  simpa only [he,mul_zero,sqrt_zero] using ht

end Subthree.Frob.Loeb
