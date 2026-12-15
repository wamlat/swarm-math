import Subthree.BranchBound

/-! Summing the uncoloured factorial identities. For each window only
the joint law of the regular pair and the two outside errors matters.
There is no independence assumption about the edge colour. -/
noncomputable section
namespace Subthree.Poisson
open Ramsey Real Finset MeasureTheory Compare Filter
open scoped ENNReal

variable {Ω M : Type}

lemma Points.vanish (p : Points M) {k : ℕ} (hk : p.n < k)
    (H : (Fin k → M) → ℝ≥0∞) :
    ((p.tuples k).map H).sum = 0 := by
  rw [p.enumerate]
  have he : p.groups k = ∅ := powersetCard_eq_empty.mpr (by simpa using hk)
  apply sum_eq_zero
  intro u _
  exact (Finset.Nonempty.ne_empty ⟨_, u.1.property⟩ he).elim

lemma Points.factorial (p : Points M) (f : M → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ENNReal.ofReal (p.grow f) =
    ∑' k : ℕ, ENNReal.ofReal (1/(k.factorial:ℝ)) *
      ((p.tuples k).map (productTest (fun _ => f))).sum := by
  rw [tsum_eq_sum (s := range (p.n+1)) (by
    intro k hk
    rw [p.vanish (Nat.lt_of_succ_le (not_lt.mp (mt mem_range.mpr hk))),mul_zero])]
  rw [p.series,ENNReal.ofReal_sum_of_nonneg (by
    intro k _; exact div_nonneg (sum_nonneg fun _ _ => prod_nonneg fun _ _ => hf _)
      (Nat.cast_nonneg _))]
  apply sum_congr rfl
  intro k _
  rw [div_eq_mul_inv,mul_comm,one_div,ENNReal.ofReal_mul (by positivity),p.enumerate,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => prod_nonneg fun _ _ => hf _)]
  rfl

lemma exp_series {x : ℝ} (hx : 0 ≤ x) :
    (∑' k : ℕ, ENNReal.ofReal (1/(k.factorial:ℝ))*ENNReal.ofReal (x^k)) =
    ENNReal.ofReal (exp x) := by
  simpa only [zero_mul,sub_zero] using power_series hx le_rfl (zero_le_one)

variable [MeasurableSpace Ω] [MeasurableSpace M]
  {μ : Measure Ω} {B : Window Ω M} {a : Model Ω M}

lemma error_meas (B : Window Ω M) (a : Model Ω M) (j : Bool) :
    Measurable (error B a j) :=
  (a.resMeas j).sub ((B.samples _ (a.jumpMeas j)).sub measurable_const)

lemma penalty_meas (B : Window Ω M) (a : Model Ω M) : Measurable (penalty B a) :=
  ((continuous_abs.measurable.comp (error_meas B a true))).add
    (continuous_abs.measurable.comp (error_meas B a false))

def rest (B : Window Ω M) (a : Model Ω M) (w : Ω) : Plane × ℝ :=
  (pair a w,penalty B a w)

lemma rest_meas (B : Window Ω M) (a : Model Ω M) : Measurable (rest B a) :=
  (pair_meas a).prodMk (penalty_meas B a)

/-- Uncoloured factorial moments with the outside variables held fixed.
For the Poisson law this follows from independent increments and the
independence of the regular pair. The integrands cannot use the colour. -/
def Background (B : Window Ω M) (a : Model Ω M) (μ : Measure Ω) : Prop :=
  ∀ (F : Plane × ℝ → ℝ≥0∞), Measurable F → ∀ f : M → ℝ,
    Measurable f → (∀ x, 0 ≤ f x) → Integrable f B.intensity → ∀ k,
    (∫⁻ w, F (rest B a w) *
        (((B.points w).tuples k).map (productTest (fun _ => f))).sum ∂μ) =
      (∫⁻ w, F (rest B a w) ∂μ) *
      ENNReal.ofReal ((∫ x, f x ∂B.intensity)^k)

lemma Background.grow (h : Background B a μ)
    {F : Plane × ℝ → ℝ≥0∞} (hm : Measurable F) {f : M → ℝ}
    (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) (hi : Integrable f B.intensity) :
    (∫⁻ w, F (rest B a w) * ENNReal.ofReal ((B.points w).grow f) ∂μ) =
    (∫⁻ w, F (rest B a w) ∂μ) * ENNReal.ofReal (exp (∫ x, f x ∂B.intensity)) := by
  let A (k : ℕ) (w : Ω) := F (rest B a w) *
    (((B.points w).tuples k).map (productTest (fun _ => f))).sum
  let c (k : ℕ) := ENNReal.ofReal (1/(k.factorial:ℝ))
  have ma (k) : Measurable (A k) := by
    apply (hm.comp (rest_meas B a)).mul
    apply B.meas
    exact (Finset.measurable_prod (f := fun i (x : Fin k → M) => f (x i)) _
      (fun i _ => hf.comp (measurable_pi_apply i))).ennreal_ofReal
  have eq (w : Ω) : F (rest B a w) * ENNReal.ofReal ((B.points w).grow f) =
      ∑' k, c k * A k w := by
    rw [Points.factorial _ _ hn,← ENNReal.tsum_mul_left]
    exact tsum_congr fun _ => mul_left_comm _ _ _
  simp_rw [eq]
  rw [lintegral_tsum (f := fun k w => c k * A k w)
    (fun k => (measurable_const.mul (ma k)).aemeasurable),
    ← exp_series (integral_nonneg hn),← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro k
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  unfold A
  rw [h F hm f hf hn hi k,mul_left_comm]

end Subthree.Poisson

