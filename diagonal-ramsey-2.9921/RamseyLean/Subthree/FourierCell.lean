import Subthree.ScaleHeight

/-! One mass segment crossed with one interval of scales. Each
coordinate has its own interpolation parameter. The mass segment can
keep either the Gaussian mass or the total variance constant. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

structure Cell where
  scale : Span
  a : ℝ
  b : ℝ
  a' : ℝ
  b' : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  ha' : 0 ≤ a'
  hb' : 0 ≤ b'
  fixed : Bool
  law : if fixed then a+b = a'+b' else a = a'

lemma start : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
lemma finish : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩

lemma blend_start (a b : ℝ) : blend 0 a b = a := by simp [blend]
lemma blend_finish (a b : ℝ) : blend 1 a b = b := by simp [blend]

namespace Cell
variable (X : Cell) {r t : ℝ} {z : ℂ}

def point (r t : ℝ) : Data :=
  ⟨blend r X.a X.a',blend r X.b X.b',blend t X.scale.c X.scale.d⟩
def phi (z : ℂ) (r t : ℝ) := Complex.exp ((X.point r t).cgf z)
def m := max X.b X.b'
def C (z : ℂ) := if X.fixed then X.scale.contrast z else X.scale.B0 z
def M (z : ℂ) := exp (max (X.a*(H z 0).re + X.b*X.scale.P z)
  (X.a'*(H z 0).re + X.b'*X.scale.P z))

lemma m_nn : 0 ≤ X.m := X.hb.trans (le_max_left _ _)
lemma M_pos (z : ℂ) : 0 < X.M z := exp_pos _
lemma b_mem (hr : r ∈ Icc (0:ℝ) 1) (t : ℝ) : (X.point r t).b ∈ Icc (0:ℝ) X.m :=
  ⟨le_blend hr X.hb X.hb', blend_le hr (le_max_left _ _) (le_max_right _ _)⟩

lemma M_ok (hz : z.re ∈ Ico (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    exp ((X.point r t).cgf z).re ≤ X.M z := by
  rw [M,Real.exp_le_exp,Data.cgf_re]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (X.scale.P_ok hz (blend_mem ht X.scale.le)) (X.b_mem hr t).1)).trans
  apply le_trans _ (blend_le hr (le_max_left _ _) (le_max_right _ _))
  simp only [point,blend]
  exact le_of_eq (by ring)

lemma phi_bound (hz : z.re ∈ Ico (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖X.phi z r t‖ ≤ X.M z := by
  rw [phi,Complex.norm_exp]
  exact X.M_ok hz hr ht

end Cell

end Cells

end Sampling

end Subthree.Marginal.Extreme
