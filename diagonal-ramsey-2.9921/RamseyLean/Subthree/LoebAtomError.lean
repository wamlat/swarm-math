import Subthree.LoebAtomExtraction

/-! The logarithmic series controls the remainder after subtracting the quadratic variance term. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {X : Ω → ℝ} {a b t x V : ℝ} {c : ℕ → ℝ}

lemma cubic_error (h : |x| ≤ 1/2) :
    |x + x^2/2 + log (1-x)| ≤ 2 * |x|^3 := by
  have ht := Real.abs_log_sub_add_sum_range_le (show |x| < 1 by linarith) 2
  norm_num [Finset.sum_range_succ] at ht
  refine ht.trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1-|x|)]
  nlinarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ |x|^3)]

theorem higher_small (ha : 0 ≤ a) (h : a * |t| ≤ 1/2) :
    |higherAtom a t| ≤ 2 * |t|^3 * a * charge a := by
  have ht : |a*t| ≤ 1/2 := by rw [abs_mul,abs_of_nonneg ha]; exact h
  have he : higherAtom a t = -((a*t+(a*t)^2/2+log (1-a*t))/2) := by
    rw [higherAtom,Marginal.atom,charge]
    ring
  rw [he,abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (div_le_div_of_nonneg_right (cubic_error ht) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [abs_mul,abs_of_nonneg ha,charge]
  ring

lemma higher_cont {f : ℕ → ℝ} (hf : Tendsto f U (𝓝 a)) (ht : a*t < 1) :
    Tendsto (fun n => higherAtom (f n) t) U (𝓝 (higherAtom a t)) := by
  have hl := (tendsto_const_nhds (x := (1:ℝ))).sub (hf.mul_const t)
  exact (((hl.log (sub_pos.mpr ht).ne').neg.sub (hf.mul_const t)).div_const 2).sub
    ((charge_tendsto hf).mul_const _)

end Subthree.Frob.Loeb
