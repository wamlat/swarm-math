import Subthree.CurveRound

/-! Bounds on the scaled integer quotients. The extra factor D in
each numerator is the working precision. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

namespace Values

namespace Series

namespace Vertex

namespace Curve

namespace Numerator

lemma divide {x y : ℝ} {a b : ℕ} (n : ℕ) (hb : 0 < b)
    (ha : (D:ℝ)^(n+1)*x ≤ a) (hy : (b:ℝ) ≤ (D:ℝ)^n*y) :
    x/y ≤ val (quot a b) := by
  have hh := D_pos
  have hh' : (0:ℝ) < b := by positivity
  apply le_trans _ (val_quot a b)
  rw [le_div_iff₀ hh]
  have he : x/y*D = (D:ℝ)^(n+1)*x/((D:ℝ)^n*y) := by
    rw [pow_succ,mul_assoc,mul_div_mul_left _ _ (pow_ne_zero _ hh.ne'),mul_comm _ x,
      mul_div_right_comm]
  rw [he]
  exact div_le_div₀ (by positivity) ha hh' hy

lemma upper {a : Gaussian} {n : ℕ} {w : ℂ} (ha : a.v = (D:ℂ)^n*w) :
    (D:ℝ)^n*‖w‖ ≤ a.upper := by
  have he := a.upper_ok
  rwa [ha,norm_mul,norm_pow,Complex.norm_natCast] at he

lemma lower (f : Freq) (c : ℕ) :
    ((residual f c).lower:ℝ) ≤ (D:ℝ)^2*‖Kernel.den f.z (val c)‖ := by
  have he := (residual f c).lower_ok
  rwa [residual_v,norm_mul,norm_pow,Complex.norm_natCast] at he

def q0 (f : Freq) (p : Point) := quot (difference f p).upper (2*D)
def q1 (f : Freq) (p : Point) (c : ℕ) :=
  quot (prim f p c).upper (residual f c).lower
def q2 (f : Freq) (p : Point) (c : ℕ) :=
  quot (bis f p c).upper ((residual f c).lower^2)

lemma q0_ok (f : Freq) (p : Point) :
    ‖diff f.z p.v‖/2 ≤ val (q0 f p) := by
  apply divide 1 (by decide) (upper (difference_v f p))
  rw [pow_one,Nat.cast_mul,Nat.cast_ofNat,mul_comm]

variable {f : Freq} {c : ℕ}
lemma q1_ok (p : Point) (hz : f.z.re ∈ Ico (0:ℝ) 1) (hc : c ≤ D) :
    ‖one f.z p.v (val c)‖/‖Kernel.den f.z (val c)‖ ≤ val (q1 f p c) :=
  divide 2 (residual_pos hz hc) (upper (prim_v f p c)) (lower f c)

lemma q2_ok (p : Point) (hz : f.z.re ∈ Ico (0:ℝ) 1) (hc : c ≤ D) :
    ‖two f.z p.v (val c)‖/‖Kernel.den f.z (val c)‖^2 ≤ val (q2 f p c) := by
  apply divide 4 (pow_pos (residual_pos hz hc) 2) (upper (bis_v f p c))
  have he := pow_le_pow_left₀ (by positivity) (lower f c) 2
  rwa [Nat.cast_pow,show (D:ℝ)^4 = ((D:ℝ)^2)^2 by ring,← mul_pow]

end Numerator

end Curve

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
