import Subthree.LikelihoodCoefficientLimit

/-! Rescale the difference of two centered quadratic forms to the unit Frobenius ball before applying the uniform moment bound. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}
open MeasureTheory ProbabilityTheory Regular Regular.Frame
variable {ε δ b c M r : ℝ} {p₁ p₂ e e' h : ScalarTest}
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {v : Vec J} {T : Matrix I I ℝ}
  {φ : ℝ → ℝ}
open Quad (vectorize flatten)
open Ent.Normal (pair_inner)
variable {P : Matrix I I ℝ} {S : Vec (I × I)}
open Ent.Normal (positive_pair axes_pair axes_positive)
variable {d : ℝ} (X : Sample)
open Ent (HasMean)
variable {k : ℕ}
variable {l : Filter Sample} {Y : Matrix I I ℝ}

omit [DecidableEq I] in
lemma center_scale (T : Matrix I I ℝ) (r : ℝ) (w : I → ℝ) :
    centerForm (r • T) w = r * centerForm T w := by
  rw [centerForm,centerForm,Matrix.smul_mul,real_inner_smul_right,Matrix.trace_smul,
    smul_eq_mul,mul_sub]

omit [DecidableEq I] in
lemma center_sub (T Y : Matrix I I ℝ) (w : I → ℝ) :
    centerForm (T-Y) w = centerForm T w - centerForm Y w := by
  rw [centerForm,centerForm,centerForm,Matrix.sub_mul,inner_sub_right,Matrix.trace_sub]
  ring

lemma center_small (J : Type) [Fintype J] (hs : Tᵀ = T) (hd : 0 < δ) (ht : ‖T‖ ≤ δ) :
    Upper (stdLaw (I ⊕ J)) (fun w => |centerForm T (fun i => w (.inl i))|)
      (δ * momentLimit 1 1 1) := by
  have hh : ‖δ⁻¹ • T‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),← div_eq_inv_mul]
    exact (div_le_one hd).mpr ht
  have he : (δ⁻¹ • T)ᵀ = δ⁻¹ • T := by rw [Matrix.transpose_smul,hs]
  have hb := (reading_power zero_le_one (show ‖(0 : Vec J)‖ ≤ 1 by simp) hh he 1 1).scale hd.le
  simpa only [pow_one,reading,zero_add,center_scale,abs_mul,abs_of_pos (inv_pos.mpr hd),
    mul_inv_cancel_left₀ hd.ne'] using! hb

lemma reading_distance (v : Vec J) (hs : Tᵀ = T) (hy : Yᵀ = Y) (n : ℕ)
    (hd : 0 < δ) (ht : ‖T^(n+1)-Y^(n+1)‖ ≤ δ) :
    Upper (stdLaw (I ⊕ J)) (fun w => |reading v T w (n+1) - reading v Y w (n+1)|)
      (δ * momentLimit 1 1 1) := by
  have hz : (T^(n+1)-Y^(n+1))ᵀ = T^(n+1)-Y^(n+1) := by
    rw [Matrix.transpose_sub,Matrix.transpose_pow,Matrix.transpose_pow,hs,hy]
  simpa only [center_sub,reading] using center_small J hz hd ht

end Chaos

end Subthree.Frob.Residual.Retain
