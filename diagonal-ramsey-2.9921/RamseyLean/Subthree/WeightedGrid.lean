import Subthree.FourierPair

/-! Positive weights and linearity of finite quadrature. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

def coeff (h : ℝ) (k : ℕ) :=
  (if k = 0 then 1 else 2) * (h * (2*π)⁻¹ * weight (h*k))

def quad (h : ℝ) (N : ℕ) (F : ℝ → ℝ) :=
  ∑ k ∈ Finset.range (N+1), coeff h k * F (h*k)

variable {h : ℝ} (N : ℕ)

lemma coeff_nn (hh : 0 ≤ h) (k : ℕ) : 0 ≤ coeff h k := by
  have hw := weight_pos (h*k)
  unfold coeff
  split <;> positivity

lemma quad_grid (p : Form) (d e : Data) (h : ℝ) :
    quad h N (fun x => (entry p d e x).re) = gridSum p d e h N := by
  rw [quad,Finset.sum_range_succ',add_comm,gridSum]
  simp [coeff,term,Nat.cast_add,mul_assoc]

lemma quad_sub (h : ℝ) (F G : ℝ → ℝ) :
    quad h N (fun x => F x - G x) = quad h N F - quad h N G := by
  simp only [quad,mul_sub,Finset.sum_sub_distrib]

lemma quad_blend (h r : ℝ) (F G : ℝ → ℝ) :
    quad h N (fun x => blend r (F x) (G x)) = blend r (quad h N F) (quad h N G) := by
  simp only [quad,blend,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

lemma quad_mono (hh : 0 ≤ h) {F G : ℝ → ℝ} (he : ∀ x, F x ≤ G x) :
    quad h N F ≤ quad h N G :=
  Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (he _) (coeff_nn hh k)

def dot (p : Form) (h : ℝ) (N : ℕ) (f g : ℝ → ℂ) :=
  quad h N (fun x => pairAt p x (f x) (g x))

def join (r : ℝ) (f g : ℝ → ℂ) : ℝ → ℂ := fun x => chord r (f x) (g x)

variable (p : Form) (h r : ℝ) (f g k : ℝ → ℂ)

lemma dot_left : dot p h N (join r f g) k = blend r (dot p h N f k) (dot p h N g k) := by
  simp only [dot,join,pairAt_left]
  exact quad_blend N h r _ _

lemma dot_right : dot p h N f (join r g k) = blend r (dot p h N f g) (dot p h N f k) := by
  simp only [dot,join,pairAt_right]
  exact quad_blend N h r _ _

end Cells

end Sampling

end Subthree.Marginal.Extreme
