import Subthree.RetentionProjectionAction

/-! Energy and approximation errors of the projection disintegrate exactly with the cell masses. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open scoped Classical
namespace Split
variable [DecidableEq W] (D : Split μ A) {a c : A}
variable [DecidableEq I] {x : A → W → Vec I}
  (s : ∀ a, Spectrum (analysis (D.part a) (x a)) 1)

omit [DecidableEq I] in
lemma selector_energy (X : Matrix W V ℝ) :
    ‖X‖^2 = ∑ a, ‖D.selector a * X‖^2 := by
  simp only [fun a => Localize.Middle.block_energy (D.select_proj a) X,
    ← inner_sum,← Matrix.sum_mul,select_total,Matrix.one_mul,real_inner_self_eq_norm_sq]

theorem projection_error (ν : Weights V) (f : W → V → ℝ) (g : A → W → V → ℝ) :
    ‖encode μ ν (fun w => g (D.tag w) w) - D.projection s * encode μ ν f‖^2 =
      D.law.mean fun a => ‖encode (D.part a) ν (g a) - (s a).E 0 * encode (D.part a) ν f‖^2 := by
  rw [D.selector_energy,Weights.mean]
  apply sum_congr rfl
  intro a _
  rw [Matrix.mul_sub,D.select_tag,D.slice_projection,← smul_sub,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,Real.sq_sqrt (D.law.nonneg _)]

theorem projection_fixes (ν : Weights V) (g : A → W → V → ℝ)
    (hg : ∀ a, ∃ Z : Matrix I V ℝ, encode (D.part a) ν (g a) = analysis (D.part a) (x a) * Z) :
    D.projection s * encode μ ν (fun w => g (D.tag w) w) =
      encode μ ν (fun w => g (D.tag w) w) := by
  apply D.select_ext
  intro a
  rw [← Matrix.mul_assoc,D.select_projection,← D.cut_piece s a,Matrix.mul_assoc,
    select_tag,Matrix.mul_smul]
  rcases (D.law.nonneg a).eq_or_lt with h|h
  · rw [← h,Real.sqrt_zero,zero_smul,zero_smul]
  obtain ⟨Z,hz⟩ := hg a
  rw [piece,ite_eq_left h,hz,← Matrix.mul_assoc,range_fixes]


end Split

end Subthree.Frob.Residual.Retain
