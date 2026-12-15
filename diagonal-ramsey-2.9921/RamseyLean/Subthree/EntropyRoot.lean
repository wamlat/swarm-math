import Subthree.EntropySelection

/-! The scalar entropy remainder dominates the squared displacement of the square root. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Ent
variable {V : Type} [Fintype V] {μ ν ρ σ θ : Weights V}
  {T B : ℝ} {f g : V → ℝ} {Ψ : Weights V → ℝ} {G : Weights V → V → ℝ}

open Frob Tensor Residual
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] {z : V → Vec I} {C : ℝ}

open _root_.Matrix Quad
variable [DecidableEq I] {a b x y k : ℝ} {A P Q : Matrix I I ℝ}

def phi (a x : ℝ) := (x+a)*Real.log ((x+a)/a) - x
def dphi (a x : ℝ) := Real.log ((x+a)/a)

lemma root_log (hx : 0 < x) (hy : 0 < y) :
    (√x - √y)^2 ≤ x * (Real.log x - Real.log y) - (x - y) := by
  have hx' := Real.sqrt_pos.2 hx
  have hy' := Real.sqrt_pos.2 hy
  have h := Real.log_le_sub_one_of_pos (div_pos hy' hx')
  rw [Real.log_div hy'.ne' hx'.ne', Real.log_sqrt hy.le, Real.log_sqrt hx.le,
    le_sub_iff_add_le, le_div_iff₀ hx'] at h
  have H := mul_le_mul_of_nonneg_right h hx'.le
  rw [mul_assoc,Real.mul_self_sqrt hx.le] at H
  nlinarith only [H,Real.sq_sqrt hx.le,Real.sq_sqrt hy.le]

lemma root_phi (ha : 0 < a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (√(x+a) - √(y+a))^2 ≤ phi a x - phi a y - (x-y)*dphi a y := by
  have hu := add_pos_of_nonneg_of_pos hx ha
  have hv := add_pos_of_nonneg_of_pos hy ha
  apply (root_log hu hv).trans_eq
  rw [phi,phi,dphi,Real.log_div hu.ne' ha.ne',Real.log_div hv.ne' ha.ne']
  ring

lemma dphi_bound (ha : 0 < a) (hx : 0 ≤ x) (hy : x ≤ y) :
    |dphi a x| ≤ dphi a y := by
  have h : 1 ≤ (x+a)/a := (one_le_div ha).2 (le_add_of_nonneg_left hx)
  rw [dphi,dphi,abs_of_nonneg (Real.log_nonneg h)]
  exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by gcongr) ha.le)


end Ent

end Subthree
