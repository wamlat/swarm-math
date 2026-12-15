import Subthree.CutoffLimit

/-! Normalize the row matrices by the power. The coefficient support
also bounds the error in recovering the original generator. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

variable [DecidableEq J]
variable [DecidableEq I]

namespace Spectrum
variable {T : Matrix I J ℝ} {t δ η : ℝ} (s : Spectrum T t)

def normalized (δ : ℝ) := t⁻¹ • s.H δ
def projected (δ : ℝ) := t⁻¹ • s.E δ

lemma norm_E (hd : 0 < δ) : ‖s.E δ‖ ≤ ‖s.H δ‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [H,E,s.p.norm_sq,s.p.norm_sq]
  refine sum_le_sum fun i _ => ?_
  unfold sharp
  split
  next h =>
    have he : soft δ (s.d i) = 1 := by
      rw [soft,capInv,max_eq_left h.le,one_div,inv_mul_cancel₀ (hd.trans h).ne']
    rw [he]
  simpa using sq_nonneg (soft δ (s.d i))

lemma normalized_bound (ht : 0 < t) (hd : 0 < δ)
    {F : Matrix J J ℝ} (hf : Fᵀ = F) (he : T*F = T) {C : ℝ} (hb : ‖F‖ ≤ C*t) :
    ‖s.normalized δ‖ ≤ C ∧ ‖s.projected δ‖ ≤ C := by
  have h := (s.H_norm hd hf he).trans hb
  unfold normalized projected
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),inv_mul_le_iff₀ ht]
  rw [mul_comm t C]
  exact ⟨h,(s.norm_E hd).trans h⟩

lemma normalized_increment (hd : 0 < δ) (h : δ ≤ η) :
    ‖s.normalized δ-s.normalized η‖^2 ≤ ‖s.normalized δ‖^2 - ‖s.normalized η‖^2 := by
  simp only [normalized,← smul_sub,norm_smul,mul_pow,← mul_sub]
  exact mul_le_mul_of_nonneg_left (s.H_increment hd h) (sq_nonneg _)

lemma normalized_error (m : ℕ) :
    ‖s.normalized (step (m+1))-s.projected (step (m+1))‖^2 ≤
      4*‖s.normalized (step (m+1))-s.normalized (step m)‖^2 := by
  have he := s.E_error (step_pos (m+1))
  rw [step_twice] at he
  simp only [normalized,projected,← smul_sub,norm_smul,mul_pow]
  rw [mul_left_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_left he (sq_nonneg _)

lemma recover (ht : 0 < t) (hd : 0 < δ) {F : Matrix J J ℝ}
    (he : T*F = T) {C : ℝ} (hb : ‖F‖ ≤ C*t) :
    ‖(1-s.E δ)*T‖ ≤ C*√δ*√t := by
  have h := s.E_compl ht hd F
  rw [Matrix.mul_assoc,he] at h
  apply h.trans
  apply (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)).trans_eq
  rw [Real.sqrt_div hd.le]
  have hp := Real.sqrt_pos.mpr ht
  field_simp
  rw [Real.sq_sqrt ht.le,mul_comm]

end Spectrum
end Subthree.Frob
