import Subthree.SupportCut

/-! A coefficient support of small Frobenius norm supplies a row
support of at most the same norm. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

lemma row_support (T : Matrix I J ℝ) {F : Matrix J J ℝ} (hf : Fᵀ = F) (he : T*F = T) :
    ∃ R : Matrix I I ℝ, R*T = T ∧ ‖R‖ ≤ ‖F‖ := by
  obtain ⟨P,H,hp,hu,hh⟩ := polar T
  have hs : Tᵀ*P = Pᵀ*T := by
    rw [← Matrix.transpose_transpose P,← Matrix.transpose_mul Pᵀ T,Matrix.transpose_transpose P,
      hh,Matrix.transpose_mul,Matrix.transpose_transpose]
  have hd : F*Tᵀ = Tᵀ := by
    have h := congrArg Matrix.transpose he
    rwa [Matrix.transpose_mul,hf] at h
  refine ⟨P*F*Pᵀ,?_,?_⟩
  · rw [Matrix.mul_assoc,← hs,Matrix.mul_assoc P,← Matrix.mul_assoc F,hd,hs,hu]
  have h := Op.right (Op.transpose hp zero_le_one) zero_le_one (P*F)
  rw [one_mul] at h
  exact h.trans ((hp _).trans_eq (one_mul _))

lemma Op.unscale {c t : ℝ} {A : Matrix I J ℝ} (ht : 0 < t) (ha : Op (t • A) c) :
    Op A (c/t) := by
  intro _ _ X
  have h := ha X
  rw [Matrix.smul_mul,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at h
  rwa [div_mul_eq_mul_div,le_div_iff₀' ht]

end Subthree.Frob
end
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

variable [DecidableEq J]
variable [DecidableEq I]

namespace Spectrum
variable {T : Matrix I J ℝ} {t δ η : ℝ} (s : Spectrum T t)

lemma H_norm (hd : 0 < δ) {F : Matrix J J ℝ} (hf : Fᵀ = F) (he : T*F = T) :
    ‖s.H δ‖ ≤ ‖F‖ := by
  obtain ⟨R,hr,hn⟩ := row_support T hf he
  have hm : R*s.H δ = s.H δ := by
    rw [s.H_transfer,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,hr]
  have h := Op.right (s.H_op hd) zero_le_one R
  rw [hm,one_mul] at h
  exact h.trans hn

lemma E_compl (ht : 0 < t) (hd : 0 < δ) :
    Op ((1-s.E δ)*T) (√(δ/t)) := by
  have h : Op (t • (((1-s.E δ)*T)*((1-s.E δ)*T)ᵀ)) δ := by
    rw [E,← s.p.one,← s.p.sub,s.row_sandwich]
    exact s.p.operator hd.le (fun i => sharp_error hd (s.dn i))
  have h' : Op ((((1-s.E δ)*T)ᵀ)ᵀ*((1-s.E δ)*T)ᵀ) (δ/t) := by
    rw [Matrix.transpose_transpose]
    exact Op.unscale ht h
  intro K _ X
  have hh := Op.transpose (Op.of_gram (div_nonneg hd.le ht.le) h') (Real.sqrt_nonneg _) X
  rwa [Matrix.transpose_transpose] at hh

lemma capped_times (ht : 0 < t) (hd : 0 < δ) :
    Op (T*s.q.capped δ s.e) (√((1/δ)/t)) := by
  apply Op.of_gram (by positivity)
  apply Op.unscale ht
  rw [Axes.capped,s.col_sandwich]
  exact s.q.operator (by positivity) (fun j => capped_error_scalar hd (s.en j))

end Spectrum
end Subthree.Frob
