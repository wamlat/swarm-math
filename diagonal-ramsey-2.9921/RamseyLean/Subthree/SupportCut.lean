import Subthree.SupportWeights

/-! The soft spectral cutoff and its comparison with a genuine
orthogonal projection. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

structure IsProj (A : Matrix I I ℝ) : Prop where
  symm : Aᵀ = A
  square : A*A = A

lemma IsProj.bound {A : Matrix I I ℝ} (h : IsProj A) : Op A 1 := by
  intro K _ X
  have he : ‖A*X‖^2 = ⟪X,A*X⟫ := by
    rw [← real_inner_self_eq_norm_sq,move_left,← Matrix.mul_assoc,h.symm,h.square]
  rw [one_mul]
  rcases (norm_nonneg (A*X)).eq_or_lt with hz|hp
  · exact hz.symm.trans_le (norm_nonneg _)
  exact le_of_mul_le_mul_right (by rw [← sq,he]; exact inner_le _ _) hp

lemma IsProj.compl [DecidableEq I] {A : Matrix I I ℝ} (h : IsProj A) :
    IsProj (1-A) := by
  constructor
  · rw [Matrix.transpose_sub,Matrix.transpose_one,h.symm]
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,h.square,sub_self,sub_zero]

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

def H (δ : ℝ) := s.p.mat (fun i => soft δ (s.d i))
def E (δ : ℝ) := s.p.mat (fun i => sharp δ (s.d i))

lemma isProj (δ : ℝ) : IsProj (s.E δ) := by
  refine ⟨s.p.symm _,?_⟩
  rw [E,← s.p.mul]
  congr 1
  funext i
  unfold sharp
  split <;> simp

lemma H_op (hd : 0 < δ) : Op (s.H δ) 1 := by
  apply s.p.operator zero_le_one
  intro i
  rw [abs_of_nonneg (soft_nn hd (s.dn i))]
  exact soft_le hd _

lemma H_transfer (δ : ℝ) : s.H δ = t • (T*s.q.capped δ s.e*Tᵀ) :=
  s.transfer (capInv δ)

lemma H_increment (hd : 0 < δ) (h : δ ≤ η) :
    ‖s.H δ - s.H η‖^2 ≤ ‖s.H δ‖^2 - ‖s.H η‖^2 := by
  simp only [H,← s.p.sub,s.p.norm_sq,← sum_sub_distrib]
  exact sum_le_sum fun i _ => soft_increment hd h (s.dn i)

lemma E_error (hd : 0 < δ) :
    ‖s.H δ - s.E δ‖^2 ≤ 4*‖s.H δ-s.H (2*δ)‖^2 := by
  simp only [H,E,← s.p.sub,s.p.norm_sq,mul_sum]
  exact sum_le_sum fun i _ => cutoff_error hd (s.d i)

end Spectrum
end Subthree.Frob
