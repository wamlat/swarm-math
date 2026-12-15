import Subthree.SegmentData

/-! Pass between a mesh of step h and the integer lattice. This
preserves the integral and the masses on the horizontal boundaries. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

def dilate (h : ℝ) (F : ℂ → ℂ) (z : ℂ) := (h:ℂ)*F ((h:ℂ)*z)
variable {h t : ℝ} {F : ℂ → ℂ}

lemma weight_scaled (hh : h ∈ Ioc (0:ℝ) 1) (x : ℝ) :
    Kernel.weight (h*x) ≤ h⁻¹^2 * Kernel.weight x := by
  rw [Kernel.weight_eq,Kernel.weight_eq,inv_pow,← mul_inv]
  apply inv_anti₀ (mul_pos (sq_pos_of_pos hh.1) (by positivity))
  rw [mul_pow,mul_add]
  nlinarith only [sq_nonneg (h-1),hh.1,hh.2,mul_nonneg hh.1.le (sub_nonneg.mpr hh.2)]

lemma mul_height (hh : 0 < h) {y : ℝ} (hy : y ∈ uIcc 0 (t/h)) :
    h*y ∈ uIcc 0 t := by
  rcases Set.mem_uIcc.mp hy with h'|h'
  · exact Set.mem_uIcc.mpr (Or.inl ⟨mul_nonneg hh.le h'.1,
      by rw [mul_comm]; exact (le_div_iff₀ hh).mp h'.2⟩)
  exact Set.mem_uIcc.mpr (Or.inr ⟨by rw [mul_comm]; exact (div_le_iff₀ hh).mp h'.1,
    mul_nonpos_of_nonneg_of_nonpos hh.le h'.2⟩)

lemma BandBound.scaled (hF : BandBound F t) (hh : h ∈ Ioc (0:ℝ) 1) :
    BandBound (dilate h F) (t/h) := by
  have hs (z : ℂ) (hz : z.im ∈ uIcc 0 (t/h)) : ((h:ℂ)*z).im ∈ uIcc 0 t := by
    simpa using mul_height hh.1 hz
  constructor
  · intro z hz
    exact ((hF.diff _ (hs z hz)).comp z (differentiableAt_id.const_mul (h:ℂ))).const_mul _
  obtain ⟨C,hc⟩ := hF.decay
  refine ⟨h*(|C| * h⁻¹^2),?_⟩
  intro z hz
  rw [dilate,norm_mul,Complex.norm_real,Real.norm_of_nonneg hh.1.le,mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hh.1.le
  apply (hc _ (hs z hz)).trans
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_le_mul (le_abs_self _) (weight_scaled hh _) (Kernel.weight_pos _).le (abs_nonneg _)

lemma dilate_int (hh : 0 < h) (F : ℂ → ℂ) :
    (∫ x, traceFn (dilate h F) x) = ∫ x, traceFn F x := by
  have he : traceFn (dilate h F) = fun x => (h:ℂ)*traceFn F (h*x) := by
    funext x
    simp [traceFn,dilate]
  rw [he,integral_const_mul,Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hh),
    Complex.real_smul,Complex.ofReal_inv,mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hh.ne')]

lemma dilate_mass (hh : 0 < h) (F : ℂ → ℂ) (t : ℝ) :
    mass (dilate h F) (t/h) = mass F t := by
  have he (x : ℝ) : ‖translate (dilate h F) (t/h) x‖ = h*‖translate F t (h*x)‖ := by
    rw [translate,dilate,norm_mul,Complex.norm_real,Real.norm_of_nonneg hh.le,translate]
    have hn := Complex.ofReal_ne_zero.mpr hh.ne'
    rw [Complex.ofReal_mul,mul_add,← mul_assoc,Complex.ofReal_div,mul_div_cancel₀ _ hn]
  unfold mass
  simp_rw [he]
  rw [integral_const_mul,Measure.integral_comp_mul_left (fun x => ‖translate F t x‖),
    abs_of_pos (inv_pos.mpr hh),smul_eq_mul,mul_inv_cancel_left₀ hh.ne']


end Sampling

end Subthree.Marginal.Extreme
