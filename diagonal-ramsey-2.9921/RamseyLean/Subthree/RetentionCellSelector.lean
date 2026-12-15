import Subthree.RetentionPolarBounds

/-! The exact mass identity and its square root for an arbitrary split, including labels of zero mass. -/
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

omit [DecidableEq W] in
lemma mass_identity (a : A) (w : W) :
    μ.mass w * Sampling.hit (D.tag w = a) = D.law.mass a * (D.part a).mass w := by
  have h := D.total (fun c v => if v = w then if c = a then 1 else 0 else 0)
  simpa [Weights.mean,Sampling.hit] using h

omit [DecidableEq W] in
lemma root_identity (a : A) (w : W) :
    Sampling.hit (D.tag w = a) * √(μ.mass w) = √(D.law.mass a) * √((D.part a).mass w) := by
  rw [← Real.sqrt_mul (D.law.nonneg _),← D.mass_identity]
  by_cases h : D.tag w = a
  · rw [Sampling.hit_one h,mul_one,one_mul]
  rw [Sampling.hit_zero h,mul_zero,Real.sqrt_zero,zero_mul]

def selector (D : Split μ A) (a : A) : Matrix W W ℝ :=
  Matrix.diagonal (fun w => Sampling.hit (D.tag w = a))

omit [Fintype I] in
lemma select_row (a : A) (X : Matrix W I ℝ) (w : W) (i : I) :
    (D.selector a * X) w i = Sampling.hit (D.tag w = a) * X w i :=
  Matrix.diagonal_mul _ _ _ _

lemma select_total : ∑ a, D.selector a = 1 := by
  ext v w
  simp only [Matrix.sum_apply,selector,Matrix.diagonal_apply,Matrix.one_apply]
  by_cases h : v = w
  · simp [h,Sampling.hit]
  simp [h]


end Split

end Subthree.Frob.Residual.Retain
