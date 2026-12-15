import Subthree.ResponseTrial

/-! Uniform error bound and its limit, independent of the finite index types. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace Normal
open Subthree.Regular.Rescale Subthree.Regular.Frame
open _root_.Matrix Frob Frob.Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] [DecidableEq I] {Q : Matrix I I ℝ}

variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {b t : ℝ}

variable {x : W → Vec I} {A K n B ε : ℝ}

variable {D H p : ℝ}

structure Data (μ : Weights W) (ν : Weights V) (L : W → V → ℝ) (n b p D H : ℝ) : Prop where
  test : ProductBound μ ν L b
  nn : 0 ≤ p
  op : Weighted.Op μ ν L p
  dilation : 0 ≤ D
  fourth : ∃ r : ℝ, 0 < r ∧ r ≤ D*n ∧
    μ.avg (fun i v => (Weighted.gram ν L r i v)^4) ≤ H

def errorBound (b K ε t A B D H n : ℝ) :=
  variableCost b K ε t A (√(√(B/n^2))) (√(D*(B+A^8*H)/√n))

lemma error_limit (b K ε t A B D H : ℝ) :
    Tendsto (errorBound b K ε t A B D H) atTop (𝓝 0) := by
  have hm := ((tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).const_div_atTop B).sqrt.sqrt
  have hd := (Real.tendsto_sqrt_atTop.const_div_atTop (D*(B+A^8*H))).sqrt
  have hu := (((hm.const_mul (K^2)).const_mul (Shape.charge K ε t A)).const_mul b).add
    (hd.const_mul (Poisson.φ (t*(K*A^2))))
  unfold errorBound variableCost
  simpa only [Real.sqrt_zero,mul_zero,add_zero] using hu

lemma Data.error (h : Data μ ν L n b p D H) (hx : Quad.Fit μ x n A B)
    (ha : 0 ≤ A) (K ε t : ℝ) :
    variableCost b K ε t A ‖Quad.momentMatrix μ x‖ (Quad.defect μ ν L x) ≤
      errorBound b K ε t A B D H n := by
  obtain ⟨r,hr,hs,hu⟩ := h.fourth
  have hm : ‖Quad.momentMatrix μ x‖ ≤ √(√(B/n^2)) := by
    apply Real.le_sqrt_of_sq_le
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact hx.moment
  have hd : Quad.defect μ ν L x ≤ √(D*(B+A^8*H)/√n) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀' (Real.sqrt_pos.mpr hx.power)]
    exact hx.error ha h.dilation hr hs hu
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hm (sq_nonneg _)) (sq_nonneg _)) h.test.pos.le)
    (mul_le_mul_of_nonneg_left hd (Poisson.φ_nn _))

end Normal
end Subthree.Ent
