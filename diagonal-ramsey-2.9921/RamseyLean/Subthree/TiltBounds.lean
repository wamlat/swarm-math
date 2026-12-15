import Subthree.TiltEnvelope

/-! Bound the entropy in terms of the length and the squared norm of the perturbation applied to one vector. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace Normal
open Subthree.Regular.Rescale Subthree.Regular.Frame
open _root_.Matrix Frob Frob.Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] [DecidableEq I] {Q : Matrix I I ℝ}

variable {A K t ε : ℝ}
namespace Shape
variable {S : Shape I} {x : Vec I}

structure Safe (S : Shape I) (K ε : ℝ) : Prop where
  size : ‖S.mat‖ ≤ K
  lower : ∀ i, ε ≤ 1 + S.d i

lemma Safe.action (h : S.Safe K ε) (hx : ‖x‖ ≤ A) : ‖S.mat*x‖ ≤ K*A :=
  (op_of_frob _ _).trans (mul_le_mul h.size hx (norm_nonneg _) ((norm_nonneg _).trans h.size))

lemma form_le (S : Shape I) (hx : ‖x‖ ≤ A) : |S.form x| ≤ A*‖S.mat*x‖ := by
  rw [form,← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

lemma Safe.exponent (h : S.Safe K ε) (hx : ‖x‖ ≤ A) (ht : 0 ≤ t) :
    |t*S.form x| ≤ t*A*(K*A) := by
  rw [abs_mul,abs_of_nonneg ht,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((S.form_le hx).trans
    (mul_le_mul_of_nonneg_left (h.action hx) ((norm_nonneg _).trans hx))) ht

lemma Safe.rent (h : S.Safe K ε) (hx : ‖x‖ ≤ A) (ht : 0 ≤ t) (he : 0 < ε) :
    t*S.form x + (S.feeSum + t*‖x + S.mat*x‖^2) ≤
      K^2/(2*ε) + t*A^2 + t*(3*A+K*A)*‖S.mat*x‖ := by
  have hl := h.action hx
  have hj := (le_abs_self _).trans (S.form_le hx)
  have hf := (S.fee_le he h.lower).trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) h.size 2) (by positivity))
  have hg := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le x (S.mat*x)).trans
    (add_le_add hx le_rfl)) 2
  have hs := mul_le_mul_of_nonneg_right hl (norm_nonneg (S.mat*x))
  linarith only [hf,mul_le_mul_of_nonneg_left hj ht,mul_le_mul_of_nonneg_left hg ht,
    mul_le_mul_of_nonneg_left hs ht]

def charge (K ε t A : ℝ) := (exp (t*A*(K*A)) *
  ((t*A)*(K^2/(2*ε) + t*A^2) + t*(3*A+K*A)))^2

lemma Safe.bound (h : S.Safe K ε) (hx : ‖x‖ ≤ A) (ht : 0 ≤ t) (he : 0 < ε) :
    S.bill t x ≤ K^2/(2*ε) + t*A^2 + 1 + charge K ε t A * ‖S.mat*x‖^2 := by
  have ha := (norm_nonneg _).trans hx
  have hk := (norm_nonneg _).trans h.size
  apply envelope (by positivity) (by positivity) ((le_abs_self _).trans (h.exponent hx ht)) _
    (norm_nonneg _) (h.rent hx ht he)
  rw [abs_mul,abs_of_nonneg ht,mul_assoc]
  exact mul_le_mul_of_nonneg_left (S.form_le hx) ht

end Shape
end Normal
end Subthree.Ent
