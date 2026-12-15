module

public import Overlaps.Gram

/-! Finite expectations and the diagonal error. -/

@[expose] public section
noncomputable section
open Finset
namespace Overlaps.Weights
variable {ι : Type*} [Fintype ι] (μ : Weights ι)

def mean (f : ι → ℝ) := ∑ i, μ.mass i * f i

lemma mean_mono {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : μ.mean f ≤ μ.mean g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.nonneg i)

lemma mean_const (a : ℝ) : μ.mean (fun _ => a) = a := by
  rw [mean, ← sum_mul, μ.total, one_mul]

lemma mean_add (f g : ι → ℝ) :
    μ.mean (fun i => f i + g i) = μ.mean f + μ.mean g := by
  simp only [mean, mul_add, sum_add_distrib]

lemma mean_sub (f g : ι → ℝ) :
    μ.mean (fun i => f i - g i) = μ.mean f - μ.mean g := by
  simp only [mean, mul_sub, sum_sub_distrib]

lemma mean_scale (a : ℝ) (f : ι → ℝ) :
    μ.mean (fun i => a * f i) = a * μ.mean f := by
  simp only [mean, mul_sum, mul_left_comm a]

lemma mean_right (a : ℝ) (f : ι → ℝ) :
    μ.mean (fun i => f i * a) = μ.mean f * a := by
  simp only [mean, sum_mul, mul_assoc]

lemma mean_le {f : ι → ℝ} {a : ℝ} (h : ∀ i, f i ≤ a) : μ.mean f ≤ a :=
  (μ.mean_mono h).trans_eq (μ.mean_const a)

lemma mean_nonneg {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ μ.mean f :=
  (μ.mean_const 0).symm.le.trans (μ.mean_mono h)

lemma mean_comm {κ : Type*} [Fintype κ] (ν : Weights κ) (f : ι → κ → ℝ) :
    μ.mean (fun i => ν.mean (f i)) = ν.mean (fun j => μ.mean (fun i => f i j)) := by
  simp only [mean, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring

lemma avg_rows (F : ι → ι → ℝ) : μ.avg F = μ.mean (fun i => μ.mean (F i)) := by
  simp only [avg, mean, mul_sum, mul_assoc]

lemma avg_columns (F : ι → ι → ℝ) :
    μ.avg F = μ.mean (fun v => μ.mean (fun i => F i v)) :=
  (μ.avg_rows F).trans (μ.mean_comm μ F)

variable [DecidableEq ι]

/-- The probability of missing the typical set or hitting the diagonal. -/
lemma exceptional_mass (T : ι → Prop) [DecidablePred T] {k : ℝ}
    (hatom : ∀ i, μ.mass i ≤ k/2) (ht : μ.mean (fun v => if T v then 0 else 1) ≤ k/2) :
    μ.avg (fun i v => if T v ∧ i ≠ v then 0 else 1) ≤ k := by
  rw [μ.avg_columns]
  have h : ∀ v, μ.mean (fun i => if T v ∧ i ≠ v then 0 else 1) ≤
      (if T v then 0 else 1) + k/2 := by
    intro v
    by_cases hv : T v
    · simp [hv, mean, ite_not, hatom v]
    · have hp := (μ.nonneg v).trans (hatom v)
      simp [hv, μ.mean_const, hp]
  have hb := μ.mean_mono h
  rw [μ.mean_add, μ.mean_const] at hb
  linarith only [hb,ht]

end Overlaps.Weights
