import Subthree.SamplingFourier

/-! Sum the geometric estimates for the positive and negative
Fourier coefficients separately. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

def positive (f : ℤ → ℂ) (n : ℕ) := f ((n:ℤ)+1)
def negative (f : ℤ → ℂ) (n : ℕ) := f (-((n:ℤ)+1))

lemma split_int {f : ℤ → ℂ} (hp : Summable (positive f)) (hn : Summable (negative f)) :
    Summable f ∧ (∑' n, f n) = f 0 + (∑' n, positive f n) + ∑' n, negative f n := by
  have he : Summable (fun n : ℕ => f (n:ℤ)) := by
    apply (summable_nat_add_iff 1).mp
    simp only [Nat.cast_add,Nat.cast_one]
    exact hp
  refine ⟨Summable.of_nat_of_neg_add_one he hn,?_⟩
  rw [tsum_of_nat_of_neg_add_one he hn,he.tsum_eq_zero_add]
  simp only [Nat.cast_zero,Nat.cast_add,Nat.cast_one,positive,negative]

lemma ratio_sum {q : ℝ} (hq : 0 < q) (M : ℝ) :
    HasSum (fun n : ℕ => exp (-q)^(n+1)*M) (M/(exp q-1)) := by
  have he := hasSum_geometric_of_lt_one (exp_pos (-q)).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos hq))
  have hi : 1-exp (-q) = (exp q-1)/exp q := by
    rw [exp_neg]
    field_simp
  have hj : (1-exp (-q))⁻¹ * exp (-q)*M = M/(exp q-1) := by
    rw [hi,exp_neg,inv_div]
    have hv := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hq)).ne'
    field_simp
  simp only [pow_succ]
  exact hj ▸ (he.mul_right _).mul_right M

lemma geometric_bound {f : ℕ → ℂ} {q M : ℝ} (hq : 0 < q)
    (hf : ∀ n, ‖f n‖ ≤ exp (-q)^(n+1)*M) :
    Summable f ∧ ‖∑' n, f n‖ ≤ M/(exp q-1) := by
  have he := ratio_sum hq M
  have hs := Summable.of_norm_bounded he.summable hf
  exact ⟨hs,(norm_tsum_le_tsum_norm hs.norm).trans
    ((hs.norm.tsum_le_tsum hf he.summable).trans_eq he.tsum_eq)⟩

def coeff (F : ℂ → ℂ) (n : ℤ) := 𝓕 (traceFn F) (n:ℝ)
def leakage (F : ℂ → ℂ) (t : ℝ) := (mass F (-t) + mass F t) / (exp (2*π*t)-1)

variable {F : ℂ → ℂ} {t : ℝ}

lemma alias_pos (ht : 0 < t) (h : BandBound F (-t)) :
    Summable (positive (coeff F)) ∧
      ‖∑' n, positive (coeff F) n‖ ≤ mass F (-t)/(exp (2*π*t)-1) := by
  apply geometric_bound (by positivity)
  intro n
  rw [positive,coeff,← Real.exp_nat_mul]
  apply (h.coefficient (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (neg_nonpos.mpr ht.le))).trans_eq
  push_cast
  ring_nf

lemma alias_neg (ht : 0 < t) (h : BandBound F t) :
    Summable (negative (coeff F)) ∧
      ‖∑' n, negative (coeff F) n‖ ≤ mass F t/(exp (2*π*t)-1) := by
  apply geometric_bound (by positivity)
  intro n
  rw [negative,coeff,← Real.exp_nat_mul]
  apply (h.coefficient (mul_nonpos_of_nonpos_of_nonneg (by push_cast; exact neg_nonpos.mpr (by positivity)) ht.le)).trans_eq
  push_cast
  ring_nf


end Sampling

end Subthree.Marginal.Extreme
