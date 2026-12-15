import Subthree.HeatStep

/-! An affine term of nonnegative slope after division by the
Gaussian is allowed in the comparison. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate

def smoothed (D m c : ℝ) (B : ℝ → ℝ) (x : ℝ) :=
  m*x+c + ∫ y, scaled D B x y

variable {D m c : ℝ} {B : ℝ → ℝ}

theorem Tail.comparison (h : Tail B) (hd : 0 < D) (hm : 0 ≤ m) (c : ℝ) :
    Comparison (smoothed D m c B) := by
  intro t ht
  obtain ⟨k,hk,he⟩ := h.threshold (div_pos ht (by positivity : 0 < 2*D))
  refine ⟨k,hk,?_⟩
  intro x
  have hi := scaled_int hd h.int
  have hh := integral_mono (((hi (x+t)).sub (hi x)).const_mul k)
    ((hi (x+t+t)).sub (hi (x+t))) (fun y => scaled_compare D k x t y (he y))
  simp only [Pi.sub_apply] at hh
  rw [integral_const_mul,integral_sub (hi (x+t)) (hi x),
    integral_sub (hi (x+t+t)) (hi (x+t))] at hh
  have hl := mul_le_of_le_one_left (mul_nonneg hm ht.le) hk.2
  unfold Step smoothed
  linarith only [hl,hh]

lemma smooth_eq (hd : 0 < D) (B : ℝ → ℝ) (m c x : ℝ) :
    heat D x * smoothed D m c B x =
      (m*x+c)*heat D x + ∫ y, B y * heat D (x-y) := by
  unfold smoothed scaled
  rw [integral_div,mul_add,mul_div_cancel₀ _ (heat_pos hd _).ne',mul_comm (heat D x)]

lemma read_cont {A : ℝ → ℂ} (ha : Integrable A) : Continuous (readout A) := by
  apply continuous_of_dominated (int_meas ha)
    (fun x => Eventually.of_forall (int_bound A x)) ha.norm
  exact Eventually.of_forall fun u => by unfold integrand oscillation; fun_prop

theorem good_of_heat {A : ℝ → ℂ} (ha : Integrable A) (hd : 0 < D)
    (hm : 0 ≤ m) (h : Tail B)
    (he : ∀ x, readout A x = (m*x+c)*heat D x + ∫ y, B y * heat D (x-y)) :
    Good A := by
  have hf (x) : readout A x = heat D x * smoothed D m c B x :=
    (he x).trans (smooth_eq hd B m c x).symm
  have hc : Continuous (smoothed D m c B) := by
    have heq : smoothed D m c B = (fun x => readout A x / heat D x) := by
      ext x
      exact (eq_div_iff (heat_pos hd _).ne').mpr ((mul_comm _ _).trans (hf x).symm)
    rw [heq]
    exact (read_cont ha).div (heat_cont _) (fun x => (heat_pos hd x).ne')
  exact ⟨ha,((h.comparison hd hm c).order hc).copy (heat_pos hd) strictMono_id hf⟩


end Inverse

end Subthree.Marginal.Extreme
