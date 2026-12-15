import Subthree.VertexError

/-! The integer domain for a grid. The displacement is the
difference of two nonnegative integers in units of a thousandth. -/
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

structure Grid where
  s : ℕ
  h : ℕ
  up : ℕ
  down : ℕ

namespace Grid
variable (G : Grid)

def offset := ((G.up:ℝ)-G.down)/1000
def param := (G.s:ℝ)/1000
def freq (k : ℕ) := (G.h:ℝ)/1000*k
def axis (k : ℕ) := Kernel.line G.param (G.freq k)
def tag (k : ℕ) : Phase :=
  ⟨G.down*G.h*k*1000000000000000000000,G.up*G.h*k*1000000000000000000000⟩

structure Valid (n : ℕ) : Prop where
  tilt : G.s ≤ 750
  freq : G.h*n ≤ 232000
  up : G.up ≤ 1000
  down : G.down ≤ 1000

def Allowed (a b : ℕ) := a+b ≤ 5*D ∧ (G.s ≤ 500 ∨ a+b ≤ D)

lemma tag_eq (k : ℕ) : (G.tag k).v = -(G.offset*G.freq k) := by
  rw [tag,Phase.v,offset,freq,D]
  push_cast
  ring

variable {G : Grid} {n k a b : ℕ}

namespace Valid
variable (h : G.Valid n)
include h

lemma offset_abs : |G.offset| ≤ 1 := by
  have hx : (G.up:ℝ) ≤ 1000 := by exact_mod_cast h.up
  have hy : (G.down:ℝ) ≤ 1000 := by exact_mod_cast h.down
  rw [offset,abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) G.up,Nat.cast_nonneg (α := ℝ) G.down]

lemma freq_mem (hk : k ≤ n) : G.freq k ∈ Icc (0:ℝ) 232 := by
  have he : (G.h:ℝ)*k ≤ 232000 := by exact_mod_cast (Nat.mul_le_mul_left G.h hk).trans h.freq
  unfold Grid.freq
  exact ⟨by positivity,by linarith only [he]⟩

lemma tag_abs (hk : k ≤ n) : |(G.tag k).v| ≤ 256 := by
  rw [tag_eq,abs_neg,abs_mul,abs_of_nonneg (h.freq_mem hk).1]
  exact (mul_le_of_le_one_left (h.freq_mem hk).1 h.offset_abs).trans
    ((h.freq_mem hk).2.trans (by norm_num))

lemma s_bound : G.s ≤ 1000 := h.tilt.trans (by decide)

lemma param_mem : G.param ∈ Icc (0:ℝ) (3/4) := by
  have ha : (G.s:ℝ) ≤ 750 := by exact_mod_cast h.tilt
  unfold Grid.param
  exact ⟨by positivity,by linarith only [ha]⟩

lemma re_mem (k : ℕ) : (G.axis k).re ∈ Icc (1/2:ℝ) (7/8) := by
  rw [axis,line_re,base]
  exact ⟨by linarith [h.param_mem.1],by linarith [h.param_mem.2]⟩

lemma im_mem (hk : k ≤ n) : (G.axis k).im ∈ Icc (0:ℝ) 232 := by
  rw [axis,line_im]
  exact ⟨mul_nonneg (by linarith [h.param_mem.2]) (h.freq_mem hk).1,
    (mul_le_of_le_one_left (h.freq_mem hk).1 (sub_le_self _ h.param_mem.1)).trans (h.freq_mem hk).2⟩

lemma size (hk : k ≤ n) : ‖G.axis k‖ ≤ 256 := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [abs_of_nonneg (show 0 ≤ (G.axis k).re from le_trans (by norm_num) (h.re_mem k).1),
    abs_of_nonneg (h.im_mem hk).1]
  linarith only [(h.re_mem k).2,(h.im_mem hk).2]

lemma domain (hk : k ≤ n) (ha : G.Allowed a b) : Domain (G.axis k) a b := by
  refine ⟨(h.re_mem k).1,(h.re_mem k).2,h.size hk,?_,?_⟩
  · rw [val,val,← add_div,div_le_iff₀ D_pos]
    exact_mod_cast ha.1
  rcases ha.2 with h₁|h₂
  · left
    rw [axis,line_re,base,param]
    linarith only [show (G.s:ℝ) ≤ 500 by exact_mod_cast h₁]
  right
  rw [val,val,← add_div,div_le_iff₀ D_pos,one_mul]
  exact_mod_cast h₂

end Valid
end Grid

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
