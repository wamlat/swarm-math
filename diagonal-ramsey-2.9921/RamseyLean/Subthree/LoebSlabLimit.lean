import Subthree.LoebSlabScale

/-! Pointwise convergence to the closed sublevel indicator, with the correct value at the boundary. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J K : Type} {H : J → Ω → ℝ} {G : K → Ω → ℝ}
variable {a b x y t : ℝ} {m n : ℕ}

lemma exp_neg_nat : Tendsto (fun n : ℕ => exp (-(n:ℝ))) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)

lemma cutoff_left (hx : 0 ≤ x) (h : x ≤ a) :
    Tendsto (fun n => (cutoff a n).eval x) atTop (𝓝 1) := by
  have ht := tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have hl := tendsto_const_nhds (x := (1:ℝ)) |>.sub ht
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
  · intro n
    simp only [Function.comp_apply,cutoff,ite_eq_left (hx.trans h)]
    have hm := (slab_left (sq_nonneg (n:ℝ)) (degreeAt a n) hx).trans
      (exp_le_exp.mpr (neg_le_neg (degree_lower n h)))
    linarith
  · intro n
    exact ((cutoff_good a n x hx).1).2

lemma cutoff_right (hx : 0 ≤ x) (h : a < x) :
    Tendsto (fun n => (cutoff a n).eval x) atTop (𝓝 0) := by
  by_cases ha : 0 ≤ a
  · have ht := exp_neg_nat.const_mul 2
    rw [mul_zero] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    · exact Eventually.of_forall fun n => ((cutoff_good a n x hx).1).1
    filter_upwards [degree_upper ha h] with n hn
    rw [cutoff,ite_eq_left ha]
    exact (slab_right _ _ hx).trans hn
  simp [cutoff,ha,ExpSum.compl_eval,ExpSum.single_eval]

theorem cutoff_limit (a : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun n => (cutoff a n).eval x) atTop (𝓝 (if x ≤ a then 1 else 0)) := by
  split
  · exact cutoff_left hx ‹_›
  · exact cutoff_right hx (lt_of_not_ge ‹_›)

end Subthree.Frob.Loeb
