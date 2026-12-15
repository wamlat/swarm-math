import Subthree.GridFraction

/-! Enclosures for the contribution of every omitted alias. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Arithmetic
open Numeric Kernel

def side (s t r q cap : Q) (W V : ℕ) :=
  num 2 * (powQ (peak s r) W * powQ (peak t q) V * cap.ehi)

def charge (s t cap : Q) (W V D : ℕ) :=
  (side s t lo hi cap W V + side s t hi lo cap W V) / num D

variable {p : Form} {s t r q cap : Q} {h y : ℝ}

lemma side_bound (W V : ℕ) (hs : s.v = p.s) (ht : t.v = p.t)
    (hy : |y| < 1/2) (hr : r.v = 1/2+y) (hq : q.v = 1/2+(-y))
    (hc : p.offset+p.z*y ≤ cap.v) :
    2 * exp (major p W V y) ≤ (side s t r q cap W V).v := by
  have hu : s.v ∈ Ico (0:ℝ) 1 := hs.symm ▸ p.hs
  have hv : t.v ∈ Ico (0:ℝ) 1 := ht.symm ▸ p.ht
  have ha := peak_bound hu hy hr
  have hb := peak_bound hv (show |-y| < 1/2 by rwa [abs_neg]) hq
  rw [hs] at ha
  rw [ht] at hb
  rw [major,exp_add,exp_add,exp_nat_mul,exp_nat_mul,side,Q.mul,Q.mul,Q.mul,pow_val,pow_val,
    Q.num_v,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul (pow_le_pow_left₀ (exp_pos _).le ha W)
      (pow_le_pow_left₀ (exp_pos _).le hb V) (by positivity) (pow_nonneg (Q.nn _) _))
    ((exp_le_exp.mpr hc).trans cap.ehi_ok) (exp_pos _).le
    (mul_nonneg (pow_nonneg (Q.nn _) _) (pow_nonneg (Q.nn _) _))) (by norm_num)

lemma charge_bound {D : ℕ} (W V : ℕ) (hs : s.v = p.s) (ht : t.v = p.t)
    (hc : ∀ y, |y| ≤ theta → p.offset+p.z*y ≤ cap.v)
    (hd : 0 < D) (he : (D:ℝ) ≤ exp (2*π*(theta/h))-1) :
    surcharge p W V h ≤ (charge s t cap W V D).v := by
  have h₁ := side_bound W V hs ht (y := -theta)
    (by rw [abs_neg,abs_of_pos theta_pos]; exact theta_lt)
    lo_eq (show hi.v = 1/2+ - -theta by rw [neg_neg,hi_eq])
    (hc _ (by rw [abs_neg,abs_of_pos theta_pos]))
  have h₂ := side_bound W V hs ht (y := theta)
    (by rw [abs_of_pos theta_pos]; exact theta_lt) hi_eq lo_eq
    (hc _ (by rw [abs_of_pos theta_pos]))
  rw [surcharge,charge,Q.div,Q.add,Q.num_v]
  exact div_le_div₀ (add_nonneg (Q.nn _) (Q.nn _)) (add_le_add h₁ h₂) (by exact_mod_cast hd) he


end Arithmetic

end Sampling

end Subthree.Marginal.Extreme
