import Subthree.SpectralBudget

/-! The matrix returned by a spectral cutoff and a certificate of the size and direction of its residual. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace Normal
open Subthree.Regular.Rescale Subthree.Regular.Frame
open _root_.Matrix Frob Frob.Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] [DecidableEq I] {Q : Matrix I I ℝ}

variable {c a η : ℝ}

structure Cut (M : Matrix I I ℝ) (c : ℝ) where
  P : Matrix I I ℝ
  pos : P.PosSemidef
  trace : P.trace ≤ c
  bounded : ‖P‖ ≤ c
  Q : Axes I
  e : I → ℝ
  a : ℝ
  nn : 0 ≤ a
  upper : ∀ i, e i ≤ a
  residual : Q.mat e = M - P
  support : ⟪M-P,P⟫ = a*c

theorem trace_cut {M : Matrix I I ℝ} (h : Mᵀ = M) (hc : 0 < c) :
    Nonempty (Cut M c) := by
  obtain ⟨Q,d,rfl⟩ := axes M h
  obtain ⟨a,ha,hs,hc'⟩ := threshold d hc
  have hp (i : I) : 0 ≤ clip d a i := le_max_right _ _
  exact ⟨Q.mat (clip d a),axes_positive Q hp,(Q.trace _).trans_le hs,
    (axes_bound Q hp).trans hs,Q,fun i => d i - clip d a i,a,ha,clip_le d a,
    Q.sub _ _,clip_inner Q d a hc'⟩

namespace Cut
variable {M : Matrix I I ℝ} (T : Cut M c)

lemma threshold_le (hc : 0 < c) : T.a ≤ ‖M-T.P‖ := by
  apply le_of_mul_le_mul_right _ hc
  rw [← T.support]
  exact (inner_le _ _).trans (mul_le_mul_of_nonneg_left T.bounded (norm_nonneg _))

lemma pairing : ⟪M,M-T.P⟫ = ‖M-T.P‖^2 + T.a*c := by
  rw [← real_inner_self_eq_norm_sq,← T.support,← inner_add_right,sub_add_cancel,
    real_inner_comm]

lemma error_le : ‖M-T.P‖ ≤ ‖M‖ := by
  rcases (norm_nonneg (M-T.P)).eq_or_lt with hz|hp
  · exact hz.symm.trans_le (norm_nonneg _)
  apply le_of_mul_le_mul_right _ hp
  rw [← pow_two]
  have hc := (norm_nonneg _).trans T.bounded
  exact (le_add_of_nonneg_right (mul_nonneg T.nn hc)).trans
    (T.pairing.symm.trans_le (inner_le _ _))

end Cut

end Normal
end Subthree.Ent
