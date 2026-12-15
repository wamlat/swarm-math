import Subthree.RunDeletionWitness

/-! A change of law and a pointwise row multiplier act by a single diagonal contraction after scaling. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Features
open _root_.Matrix Rates
variable {I J K W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype W] [Fintype V]
  {μ σ ρ τ : Weights W} {ν γ : Weights V}
  {n : ℕ} {B C D : ℝ} {z : W → Vec I} {x : W → Vec J} {y : W → Vec K}

open Residual.Pivot Ent.Normal
variable {π₀ : Weights W} {γ₀ : Bool → Weights V}
  {P : W → W → ℝ} {H : Bool → W → V → ℝ}
  {Q : W → V → ℝ} {ξ a b : ℝ}

def Tracks (z : W → Vec I) (ν : Weights V) (Q : W → V → ℝ) (a : ℝ) :=
  Block z (fun v => a • view ν Q v)

omit [Fintype W] in
lemma Block.tracks (h : Block z (view ν Q)) : Tracks z ν Q 1 := by
  simpa only [Tracks,one_smul] using h

omit [Fintype W] in
theorem Block.weighted (h : Block z (view ν Q)) {f : V → ℝ}
    (hf : ∀ y, |a*√(γ.mass y)*f y| ≤ √(ν.mass y)) :
    Tracks z γ (fun v y => f y * Q v y) a := by
  classical
  let d := fun y => (a*√(γ.mass y)*f y) / √(ν.mass y)
  have hd (y) : |d y| ≤ 1 := by
    have hp := Real.sqrt_nonneg (ν.mass y)
    rcases hp.eq_or_lt with he|he
    · simp [d,← he]
    unfold d
    rw [abs_div,abs_of_pos he,div_le_one he]
    exact hf y
  have he (y) : d y * √(ν.mass y) = a*√(γ.mass y)*f y := by
    by_cases hy : √(ν.mass y) = 0
    · have hz := abs_nonpos_iff.mp ((hf y).trans_eq hy)
      rw [hy,mul_zero,hz]
    exact div_mul_cancel₀ _ hy
  have ha : Op (Matrix.diagonal d) 1 := Op.diag zero_le_one hd
  have eq : (fun v => Matrix.diagonal d * view ν Q v) =
      (fun v => a • view γ (fun v y => f y * Q v y) v) := by
    funext v
    ext y _
    rw [Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul]
    simp only [view,Pivot.scalar,Tensor.vec,Matrix.of_apply]
    rw [← mul_assoc,he]
    ring
  unfold Tracks
  rw [← eq]
  exact h.map ha


end Features

end Subthree
