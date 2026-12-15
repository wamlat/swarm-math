import Subthree.RunResponse

/-! Two positive semidefinite approximants give a quantitative lower bound for the original Frobenius pairing. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace Normal
open Subthree.Regular.Rescale Subthree.Regular.Frame
open _root_.Matrix Frob Frob.Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] [DecidableEq I] {Q : Matrix I I ℝ}

variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {b t : ℝ}

variable {x : W → Vec I} {A K n B ε : ℝ}

variable {D H p : ℝ}

variable {c η δ : ℝ}

variable {P : Matrix I I ℝ}

omit [DecidableEq I] in
lemma positive_pair (hp : P.PosSemidef) (hq : Q.PosSemidef) : 0 ≤ ⟪P,Q⟫ := by
  obtain ⟨s⟩ := positive_root hp
  rw [← s.square,move_right,s.symm]
  exact positive_energy hq s.S

lemma norm_trace (hp : P.PosSemidef) : ‖P‖ ≤ P.trace := by
  classical
  obtain ⟨q,d,rfl⟩ := axes P (positive_symm hp)
  have h := hp.conjTranspose_mul_mul_same q.Q
  rw [Matrix.conjTranspose_eq_transpose_of_trivial,q.diag,Matrix.posSemidef_diagonal_iff] at h
  rw [q.trace]
  exact axes_bound q h

lemma cone_pair (hp : P.PosSemidef) (hq : Q.PosSemidef) (hp' : P.trace ≤ c)
    (hq' : Q.trace ≤ c) (S T : Matrix I I ℝ) :
    -⟪S,T⟫ ≤ (‖S-P‖^2 + ‖T-Q‖^2) / 2 + c*(‖S-P‖+‖T-Q‖) := by
  have h (U V : Matrix I I ℝ) : -⟪U,V⟫ ≤ ‖U‖ * ‖V‖ := by
    simpa only [inner_neg_left,norm_neg] using inner_le (-U) V
  have h₁ := (h P (T-Q)).trans (mul_le_mul_of_nonneg_right ((norm_trace hp).trans hp') (norm_nonneg _))
  have h₂ := (h (S-P) Q).trans (mul_le_mul_of_nonneg_left ((norm_trace hq).trans hq') (norm_nonneg _))
  have h₃ := h (S-P) (T-Q)
  simp only [inner_sub_left,inner_sub_right] at h₁ h₂ h₃
  nlinarith only [positive_pair hp hq,h₁,h₂,h₃,sq_nonneg (‖S-P‖-‖T-Q‖)]

end Normal
end Subthree.Ent
