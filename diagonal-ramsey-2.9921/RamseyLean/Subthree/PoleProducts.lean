import Subthree.Interlace

/-! The integral parts of cumulative gamma shapes contribute pure
products of simple factors. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate

inductive Poles : (ℝ → ℂ) → Prop
  | one : Poles (fun _ => 1)
  | single (σ : ℝ) : Poles (simple σ)
  | mul {A B : ℝ → ℂ} (h : Poles A) (k : Poles B) : Poles (fun u => A u * B u)

namespace Poles
variable {A B : ℝ → ℂ}

lemma power (σ : ℝ) (n : ℕ) : Poles (fun u => simple σ u ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul (single σ)

lemma bound (h : Poles A) (u : ℝ) : ‖A u‖ ≤ 1 := by
  induction h with
  | one => simp
  | single => exact simple_bound _ _
  | mul _ _ ih ik =>
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ik).trans ih

lemma reflect (h : Poles A) : Poles (fun u => A (-u)) := by
  induction h with
  | one => exact one
  | single σ =>
    have he : (fun u => simple σ (-u)) = simple (-σ) := by funext u; simp [simple,linear]
    rw [he]
    exact single _
  | mul _ _ ih ik => exact ih.mul ik

lemma good (h : Poles A) (k : Good B) : Good (fun u => B u * A u) := by
  induction h generalizing B with
  | one => simpa using k
  | single σ =>
    by_cases he : σ = 0
    · simpa only [he,simple_zero,mul_one] using k
    rw [simple_pole he]
    exact k.attach_pole (one_div_ne_zero he)
  | mul _ _ ih ik =>
    simp only [← mul_assoc]
    exact ik (ih k)

end Poles

end Inverse

end Subthree.Marginal.Extreme
