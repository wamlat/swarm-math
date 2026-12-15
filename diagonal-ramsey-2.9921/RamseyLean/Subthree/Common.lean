import Subthree.Background

/-! Transfer the two branches back to the minimum on the original
regular law. The uncoloured reweighting only acts on the window.
The common truncation penalty is kept until the final limit. -/
noncomputable section
namespace Subthree.Poisson
open Ramsey Real Finset MeasureTheory Compare Filter
open scoped ENNReal

variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {μ : Measure Ω} {B : Window Ω M} {a : Model Ω M} {D : M → ℝ}

lemma Background.cancel (h : Background B a μ)
    {F : Plane × ℝ → ℝ≥0∞} (hm : Measurable F)
    (hd : Measurable D) (hn : ∀ i, 0 ≤ D i) (hi : Integrable (norm D) B.intensity) :
    (∫⁻ w, F (rest B a w) *
      ENNReal.ofReal (exp ((B.points w).total D - compensator B D)) ∂μ) =
    ∫⁻ w, F (rest B a w) ∂μ := by
  have hh := h.grow hm (f := norm D) (hd.exp.sub measurable_const)
    (fun x => sub_nonneg.mpr (one_le_exp_iff.mpr (hn x))) hi
  unfold norm at hh
  simp_rw [Points.grow_exp] at hh
  let c := compensator B D
  have he (w : Ω) :
      F (rest B a w)*ENNReal.ofReal (exp ((B.points w).total D-c)) =
      F (rest B a w)*ENNReal.ofReal (exp ((B.points w).total D)) * ENNReal.ofReal (exp (-c)) := by
    rw [sub_eq_add_neg,exp_add,ENNReal.ofReal_mul (exp_pos _).le,mul_assoc]
  change (∫⁻ w, F (rest B a w)*ENNReal.ofReal (exp ((B.points w).total D-c)) ∂μ) = _
  simp_rw [he]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,hh,mul_assoc,
    ← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  change _ * ENNReal.ofReal (exp (c+ -c)) = _
  simp

def guarded (T : Test) (z : Plane × ℝ) :=
  T.score z.1 * ENNReal.ofReal (exp (-z.2))

def safe (B : Window Ω M) (T : Test) (a : Model Ω M) (w : Ω) :=
  guarded T (rest B a w)

lemma meas_guarded (T : Test) : Measurable (guarded T) :=
  (T.measurable.comp measurable_fst).mul measurable_snd.neg.exp.ennreal_ofReal

lemma meas_target (B : Window Ω M) (a : Model Ω M) (D : M → ℝ) (j : Bool)
    (t W : ℝ) (hd : Measurable D) : Measurable (target B a D j t W) := by
  have hr : Measurable (regular a j t) :=
    (a.regMeas _).add (measurable_const.mul (a.regMeas _))
  have hl : Measurable (logWeight B a D) :=
    ((B.samples D hd).sub measurable_const).sub (penalty_meas B a)
  exact measurable_const.mul (hit_meas a j _ (hr.add hl))

lemma selected (T : Test) (a : Model Ω M) (B : Window Ω M) (D : M → ℝ) (w : Ω) :
    safe B T a w * ENNReal.ofReal (exp ((B.points w).total D - compensator B D)) ≤
      ENNReal.ofReal (target B a D true T.t T.u w + target B a D false T.s T.v w) := by
  have hx : 0 ≤ min (T.red (pair a w)) (T.blue (pair a w)) :=
    le_min (mul_nonneg T.hu.le (exp_pos _).le) (mul_nonneg T.hv.le (exp_pos _).le)
  let z := (B.points w).total D - compensator B D
  have hz : exp (-penalty B a w)*exp z = exp (logWeight B a D w) := by
    rw [← exp_add]
    unfold z logWeight
    congr 1
    ring
  unfold safe guarded rest Test.score
  dsimp only
  rw [mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le,hz,← ENNReal.ofReal_mul hx]
  apply ENNReal.ofReal_mono
  unfold target
  rw [pay_eq,pay_eq]
  cases he : a.colour w
  · simp only [Bool.true_eq_false,↓reduceIte,mul_zero,zero_add]
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (exp_pos _).le).trans_eq
    unfold Test.blue pair regular
    simp only [Bool.not_false,exp_add]
    ring
  · simp only [Bool.false_eq_true,↓reduceIte,mul_zero,add_zero]
    apply (mul_le_mul_of_nonneg_right (min_le_left _ _) (exp_pos _).le).trans_eq
    unfold Test.red pair regular
    simp only [Bool.not_true,exp_add]
    ring

def Paid (B : Window Ω M) (μ : Measure Ω) (a : Model Ω M) (T : Test) (P : ℝ) :=
  (∫⁻ w, safe B T a w ∂μ) ≤ ENNReal.ofReal P

theorem common (h : Background B a μ) {T : Test} {P x y : ℝ}
    (hd : Measurable D) (hn : ∀ i, 0 ≤ D i) (hi : Integrable (norm D) B.intensity)
    (r : Bound μ (target B a D true T.t T.u) x)
    (b : Bound μ (target B a D false T.s T.v) y)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (he : x+y ≤ P) : Paid B μ a T P := by
  have hr := r.add b hx hy (meas_target B a D true T.t T.u hd)
  unfold Paid safe
  rw [← h.cancel (meas_guarded T) hd hn hi]
  exact (lintegral_mono (selected T a B D)).trans (hr.trans (ENNReal.ofReal_mono he))

end Subthree.Poisson

