import Subthree.PolyScale

/-! Fixed-point upper bounds on the norms at the midpoint. The
divided differences are used only for positive midpoints. -/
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

open Numerator

def moment (p : Point) := Root.modulus p + prec
def gap (f : Freq) (p : Point) := q0 f p + prec
def slope (f : Freq) (p : Point) (c : ℕ) := ratio (q1 f p c + 2*prec) c
def curvature (f : Freq) (p : Point) (c : ℕ) :=
  ratio (D*(q2 f p c + 6*prec)) (2*c^2)

lemma val_curvature (a c : ℕ) : val a / (2*val c^2) ≤ val (ratio (D*a) (2*c^2)) := by
  apply le_trans _ (val_ratio _ _)
  rw [val,val]
  push_cast
  have hd := D_pos
  rw [div_pow,← mul_div_assoc,div_div_eq_mul_div]
  field_simp
  exact le_rfl

variable {f : Freq} {p : Point} {c : ℕ}

structure Good (f : Freq) (p : Point) (c : ℕ) : Prop where
  strip : f.z.re ∈ Ico (0:ℝ) 1
  unit : c ≤ D
  error : ‖p.v - H f.z (val c)‖ ≤ val prec

namespace Good
variable (h : Good f p c)
include h

lemma moment_ok : ‖H f.z (val c)‖ ≤ val (moment p) := by
  rw [moment,val_add,add_comm]
  apply (norm_le_norm_sub_add _ p.v).trans
  rw [norm_sub_rev]
  exact add_le_add h.error (Root.modulus_ok p)

lemma gap_ok : ‖H f.z (val c)-f.z^2/2‖ ≤ val (gap f p) := by
  rw [gap,val_add]
  exact (diff_bound h.error).trans (add_le_add (q0_ok _ _) le_rfl)

lemma slope_ok (hc : 0 < val c) : ‖Cells.first f.z (val c)‖ ≤ val (slope f p c) := by
  apply le_trans _ (ratio_le _ _)
  rw [le_div_iff₀ hc,mul_comm,val_add,val_scale,Nat.cast_ofNat]
  exact (Numerator.first_bound (Kernel.ne h.strip (val_unit h.unit)) hc h.error).trans
    (add_le_add (q1_ok _ h.strip h.unit) le_rfl)

lemma curvature_ok (hc : 0 < val c) : ‖second f.z (val c)‖ ≤ val (curvature f p c) := by
  apply le_trans _ (val_curvature _ _)
  rw [le_div_iff₀ (by positivity),mul_comm,val_add,val_scale,Nat.cast_ofNat]
  exact (Numerator.second_bound (Kernel.ne h.strip (val_unit h.unit)) hc h.error).trans
    (add_le_add (q2_ok _ h.strip h.unit) le_rfl)

end Good

end Curve

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
