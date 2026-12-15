import Subthree.AnswerGram

/-! Absorb arbitrary bounded nonnegative row weights into regular arrays before taking the response. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {n A B K ε t r : ℝ}

variable {R : W → V → ℝ} {f : V → ℝ}

variable {h g : W → ℝ} {D : ℝ} {z : W → Vec I}

def mask (h : W → ℝ) (x : W → Vec I) (i : W) := √(h i) • x i

omit [Fintype W] in
lemma masked_pair (hh : ∀ i, h i ∈ Set.Icc 0 D) (hg : ∀ i, g i ∈ Set.Icc 0 D)
    (x z : W → Vec I) (i j : W) :
    ⟪mask h x i,mask g z j⟫^2 = (h i*g j) * ⟪x i,z j⟫^2 := by
  rw [mask,mask,real_inner_smul_left,real_inner_smul_right,mul_pow,mul_pow,
    Real.sq_sqrt (hh i).1,Real.sq_sqrt (hg j).1,mul_assoc]

theorem Fit.masked (hx : Fit μ x n A B) (hd : 1 ≤ D) (hh : ∀ i, h i ∈ Set.Icc 0 D) :
    Fit μ (mask h x) n (D*A) (D^4*B) := by
  have hD : 0 ≤ D := zero_le_one.trans hd
  refine ⟨hx.power,fun i => ?_,?_⟩
  · rw [mask,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul ((Real.sqrt_le_iff).mpr ⟨hD,(hh i).2.trans (by nlinarith)⟩)
      (hx.length _) (norm_nonneg _) hD
  apply le_trans _ (mul_le_mul_of_nonneg_left hx.fourth (pow_nonneg hD 4))
  rw [mul_left_comm (D^4),← μ.avg_scale (D^4)]
  refine mul_le_mul_of_nonneg_left (μ.avg_mono fun i j => ?_) (sq_nonneg _)
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul,masked_pair hh hh,mul_pow,
    pow_mul D,pow_mul ⟪x i,x j⟫]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (hh i).1 (hh j).1)
    (by rw [pow_two]; exact mul_le_mul (hh i).2 (hh j).2 (hh j).1 hD) 2) (sq_nonneg _)

end Quad
end Subthree.Frob
