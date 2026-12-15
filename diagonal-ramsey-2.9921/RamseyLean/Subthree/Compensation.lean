import Subthree.TwoTerms

/-! The error for both colours is bounded at once by the sum of the
two absolute compensation errors. It vanishes along the windows. -/
noncomputable section
namespace Subthree.Poisson
open Ramsey Real Finset MeasureTheory
variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {B : Window Ω M} {a : Model Ω M} {j : Bool} {D : M → ℝ} {t W P : ℝ}
  {s : Route a D j t W P}

lemma err_le (a : Model Ω M) (B : Window Ω M) (j : Bool) (w : Ω)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    -penalty B a w ≤ error B a j w + t*error B a (!j) w := by
  have hv : |t*error B a (!j) w| ≤ |error B a (!j) w| := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  have he : penalty B a w = |error B a j w| + |error B a (!j) w| := by
    cases j <;> simp [penalty,add_comm]
  rw [he]
  linarith only [hv,neg_le_abs (error B a j w),neg_le_abs (t*error B a (!j) w)]

lemma offset (w : Ω) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ k, Integrable (a.jump k) B.intensity) :
    regular a j t w - compensator B D - penalty B a w + (B.points w).total (a.B j t) ≤
      Route.otherOffset B a D j t + a.score (.deleted j t) w := by
  have hh := err_le a B j w ht
  unfold Route.otherOffset regular Model.score
  simp only [Mode.eval,Model.totalScore,Model.B,Points.total,sum_add_distrib,← mul_sum,
    integral_add (h j) ((h (!j)).const_mul t),integral_const_mul]
  unfold error Points.total at hh
  linarith only [hh]

lemma Route.mid_offset (w : Ω) (h : s.Finite B) :
    regular a j t w - compensator B D - penalty B a w + (B.points w).total s.H ≤
      s.mainOffset B + s.middle B w := by
  have hv : (s.v.val:ℝ) ∈ Set.Icc (0:ℝ) 1 := by
    exact ⟨by exact_mod_cast s.v.property.1,by exact_mod_cast s.v.property.2.le⟩
  have h1 := mul_le_mul_of_nonneg_left (err_le a B j w hv) s.hb.1
  have h2 := mul_le_mul_of_nonneg_left (err_le a B j w
    (show (0:ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩)) (sub_nonneg.mpr s.hb.2)
  have h3 := congrArg (fun x => x*a.regular (!j) w) s.mix
  unfold mainOffset middle regular Model.score H
  simp only [Mode.eval,Model.totalScore,Model.B,Points.total,sum_add_distrib,← mul_sum,
    integral_add (h.jump j) ((h.jump (!j)).const_mul (s.v.val:ℝ)),integral_const_mul]
  unfold error Points.total at h1 h2
  linarith only [h1,h2,h3]

lemma scalar {x b h d r m z : ℝ} (hz : 0 ≤ z)
    (ht : exp d ≤ exp h + exp b*z)
    (hl : x+h ≤ m) (hr : x+b ≤ r) :
    exp (x+d) ≤ exp m + exp r*z := by
  rw [exp_add]
  apply (mul_le_mul_of_nonneg_left ht (exp_pos x).le).trans
  rw [mul_add,← mul_assoc,← exp_add,← exp_add]
  exact add_le_add (exp_le_exp.mpr hl) (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hr) hz)

lemma Route.point (h : s.Finite B) (ht : t ∈ Set.Icc (0:ℝ) 1) (w : Ω) :
    target B a D j t W w ≤ s.mainTerm B w + s.otherTerm B w := by
  unfold target mainTerm otherTerm branch
  simp only [pay_eq,payoff,reduceCtorEq,Option.some.injEq,false_or]
  split
  · rw [mul_assoc W, mul_assoc W (exp _), ← mul_add]
    apply mul_le_mul_of_nonneg_left _ s.hw.le
    rw [← exp_add,← mul_assoc (exp (otherOffset ..)),← exp_add]
    have he := scalar (s.shift_nn B w) (s.prod (B.points w)) (s.mid_offset w h)
      (offset (D := D) (j := j) w ht h.jump)
    unfold logWeight
    exact (by ring_nf at he ⊢; exact he)
  · simp

end Subthree.Poisson

