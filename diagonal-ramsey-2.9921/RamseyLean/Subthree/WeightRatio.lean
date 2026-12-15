import Subthree.TransformRange

/-! Rational approximation of the coefficient of a single
frequency. Frequency zero uses half the symmetric weight. -/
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

namespace Weight

def index (h k : ℕ) :=
  if k = 0 then 500000 else 250000+(h*k)^2
def mass (h k : ℕ) := (1000:ℝ)*h/index h k
def piLo : ℕ := 3141592653589793238460000000
def code (h k : ℕ) := chop (1000*h*D) (piLo*index h k)
def trueVal (h k : ℕ) := coeff ((h:ℝ)/1000) k

lemma index_lb (h k : ℕ) : 250000 ≤ index h k := by
  rw [index]
  split <;> omega

lemma weight_eq (h k : ℕ) : trueVal h k = mass h k / π := by
  rw [trueVal,coeff,Kernel.weight_eq,mass,index]
  split_ifs with he
  · subst k
    push_cast
    ring
  push_cast
  have hh : 0 < 250000 + ((h:ℝ)*k)^2 := by positivity
  have hu : 0 < 1/4+((h:ℝ)/1000*k)^2 := by positivity
  field_simp
  ring

lemma mass_mem {h : ℕ} (hh : h ≤ 150) (k : ℕ) : mass h k ∈ Icc (0:ℝ) 1 := by
  have he : (250000:ℝ) ≤ index h k := by exact_mod_cast index_lb _ _
  have ha : (h:ℝ) ≤ 150 := by exact_mod_cast hh
  unfold mass
  exact ⟨by positivity,(div_le_one (by linarith only [he])).mpr (by linarith only [ha,he])⟩

lemma pi_bounds : 3 ≤ val piLo ∧ val piLo ≤ π ∧ π ≤ val piLo + 1/10^20 := by
  norm_num [val,piLo,D]
  constructor <;> linarith only [Real.pi_gt_d20,Real.pi_lt_d20]

lemma ratio_eq (h k : ℕ) :
    ((1000*h*D:ℕ):ℝ)/(piLo*index h k:ℕ) = mass h k / val piLo := by
  have hd := D_pos
  rw [mass,val]
  push_cast
  rw [div_div_eq_mul_div]
  ring

end Weight

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
