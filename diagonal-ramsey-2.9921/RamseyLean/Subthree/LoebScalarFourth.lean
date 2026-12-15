import Subthree.LoebGramFactor

/-! Recover the Gaussian fourth moment from the variance of the centred square, including the zero-variance case. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {X : Ω → ℝ} {a b t x V : ℝ} {c : ℕ → ℝ}
variable [IsProbabilityMeasure ν] {F : ℕ → Ω → ℝ} {q : ℝ}
variable {Y : Ω → ℝ} {H : J → Ω → ℝ}

omit [IsProbabilityMeasure ν] in
lemma Normal.center_lp (h : Normal ν X) (hm : Measurable X) (hx : MemLp X 2 ν) :
    MemLp (fun ω => X ω ^ 2 - second ν X) 2 ν := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
  by_cases he : second ν X = 0
  · have hz := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hx.integrable_sq).mp he
    apply (integrable_zero _ _ _).congr
    filter_upwards [hz] with ω hw
    simp [show X ω ^ 2 = 0 from hw,he]
  apply Integrable.of_integral_ne_zero
  rw [h.atom_second hm (d := second ν X) rfl]
  exact div_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num) he)) (by norm_num)

lemma Normal.sq_lp (h : Normal ν X) (hm : Measurable X) (hx : MemLp X 2 ν) :
    MemLp (fun ω => X ω ^ 2) 2 ν := by
  have ht := (h.center_lp hm hx).add (memLp_const (second ν X))
  simpa only [Pi.add_def,sub_add_cancel] using ht

theorem Normal.fourth (h : Normal ν X) (hm : Measurable X) (hx : MemLp X 2 ν) :
    (∫ ω, X ω ^ 4 ∂ν) = 3 * second ν X ^ 2 := by
  let d := second ν X
  have he (ω) : X ω ^ 4 = (X ω ^ 2 - d)^2 + 2*d * X ω ^ 2 - d^2 := by ring
  have hc := (h.center_lp hm hx).integrable_sq
  have hs := hx.integrable_sq.const_mul (2*d)
  simp_rw [he]
  rw [integral_sub (show Integrable (fun ω => (X ω ^ 2 - d)^2 + 2*d*X ω^2) ν from hc.add hs) (integrable_const _),integral_add hc hs,
    h.atom_second hm (d := d) rfl,integral_const_mul,integral_const]
  simp only [probReal_univ,one_smul]
  unfold d second
  ring

end Subthree.Frob.Loeb
