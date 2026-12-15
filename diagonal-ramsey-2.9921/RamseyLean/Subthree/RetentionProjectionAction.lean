import Subthree.RetentionProjectionSum

/-! The global action against a coded rectangular matrix is exactly the normalized action in each cell. -/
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

lemma slice_projection (ν : Weights V) (f : W → V → ℝ) (a : A) :
    D.selector a * (D.projection s * encode μ ν f) =
      √(D.law.mass a) • ((s a).E 0 * encode (D.part a) ν f) := by
  rw [← Matrix.mul_assoc,D.select_projection,← D.cut_piece s a,
    Matrix.mul_assoc,D.select_encode,Matrix.mul_smul]
  rcases (D.law.nonneg a).eq_or_lt with h|h
  · rw [← h,Real.sqrt_zero,zero_smul,zero_smul]
  rw [piece,ite_eq_left h]

omit [DecidableEq I] in
lemma select_tag (ν : Weights V) (g : A → W → V → ℝ) (a : A) :
    D.selector a * encode μ ν (fun w => g (D.tag w) w) =
      √(D.law.mass a) • encode (D.part a) ν (g a) := by
  rw [← D.select_encode]
  ext w v
  rw [select_row,select_row]
  by_cases h : D.tag w = a
  · simp only [encode,Matrix.of_apply,h]
  rw [Sampling.hit_zero h,zero_mul,zero_mul]

omit [DecidableEq I] [Fintype V] in
lemma select_ext {L R : Matrix W V ℝ} (h : ∀ a, D.selector a * L = D.selector a * R) : L = R := by
  have he := congrArg (fun f : A → Matrix W V ℝ => ∑ a, f a) (funext h)
  simpa only [← Matrix.sum_mul,select_total,Matrix.one_mul] using he


end Split

end Subthree.Frob.Residual.Retain
