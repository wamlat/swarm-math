import Subthree.IntComplex

/-! Explicit integer representatives for the three complex inputs
at a midpoint. -/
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

def axis (f : Freq) : Gaussian := ⟨⟨f.r,0⟩,⟨f.i,0⟩⟩
def offset (p : Point) : Gaussian := ⟨⟨p.r,center⟩,⟨p.i,center⟩⟩
def residual (f : Freq) (c : ℕ) : Gaussian :=
  ⟨⟨D^2,c*f.r⟩,⟨0,c*f.i⟩⟩

lemma axis_v (f : Freq) : (axis f).v = D*f.z := by
  simp only [Gaussian.v,Diff.v,Diff.r,axis,Freq.z,val]
  push_cast
  have hd : (D:ℂ) ≠ 0 := by exact_mod_cast (by decide : D ≠ 0)
  field_simp
  ring

lemma offset_v (p : Point) : (offset p).v = D*p.v := by
  simp only [Gaussian.v,Diff.v,Diff.r,offset,Point.v,read]
  push_cast
  have hd : (D:ℂ) ≠ 0 := by exact_mod_cast (by decide : D ≠ 0)
  field_simp

lemma residual_v (f : Freq) (c : ℕ) : (residual f c).v = (D:ℂ)^2*Kernel.den f.z (val c) := by
  simp only [Gaussian.v,Diff.v,Diff.r,residual,Kernel.den,Freq.z,val]
  push_cast
  have hd : (D:ℂ) ≠ 0 := by exact_mod_cast (by decide : D ≠ 0)
  field_simp
  ring

lemma residual_pos {f : Freq} {c : ℕ} (hz : f.z.re ∈ Ico (0:ℝ) 1) (hc : c ≤ D) :
    0 < (residual f c).lower := by
  have ha : val c*f.z.re < 1 :=
    (mul_le_of_le_one_left hz.1 (val_unit hc).2).trans_lt hz.2
  rw [Freq.re,val,val,div_mul_div_comm,div_lt_one (mul_pos D_pos D_pos),← sq] at ha
  have hh : c*f.r < D^2 := by exact_mod_cast ha
  apply Root.lo_pos
  change 0 < delta (D^2) (c*f.r)
  unfold delta
  omega

end Curve

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
