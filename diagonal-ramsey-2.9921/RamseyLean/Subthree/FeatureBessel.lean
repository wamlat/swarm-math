import Subthree.FeatureExpansion

/-! In a diagonal expansion each feature column has at most unit energy after normalization. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Coupling
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {a b c d t s ℓ r : ℝ}
  {p q : I → ℝ} {f g : J → ℝ}
  {M R S X Y Z : Matrix W W ℝ} {u v : Vec W}

variable {Ω : Type} {H : Ω → W → ℝ} {e κ : W → ℝ} {γ : Ω → ℝ}

variable [DecidableEq W] {A : Axes W}

lemma Expansion.diagonal_test (h : Expansion (Matrix.diagonal e) H) (o : Ω) (x : W → ℝ) :
    (∑ i, x i * H o i)^2 ≤ ∑ i, x i*e i*x i := by
  have hh := (h.map (Tensor.vec x)ᵀ).entry o ()
  rw [Matrix.transpose_transpose,Matrix.mul_apply] at hh
  simpa only [Matrix.mul_diagonal,mapped,Tensor.vec,Matrix.of_apply,Matrix.transpose_apply]
    using hh

omit [Fintype W] in
lemma Expansion.diagonal_entry (h : Expansion (Matrix.diagonal e) H) (o : Ω) (i : W) :
    H o i^2 ≤ e i := by simpa only [Matrix.diagonal_apply_eq] using h.entry o i

lemma Expansion.bessel (h : Expansion (Matrix.diagonal e) H) (o : Ω) :
    ∑ i, H o i^2/e i ≤ 1 := by
  have he := h.diagonal_test o (fun i => H o i/e i)
  have h₁ (i : W) : H o i/e i * H o i = H o i^2/e i := by ring
  have h₂ (i : W) : H o i/e i * e i * (H o i/e i) = H o i^2/e i := by
    by_cases hi : e i = 0
    · simp [hi]
    rw [div_mul_cancel₀ _ hi]
    ring
  simp only [h₁,h₂] at he
  nlinarith only [he]

lemma Expansion.axes (h : Expansion (A.mat e) H) :
    Expansion (Matrix.diagonal e) (mapped A.Qᵀ H) := by
  have hh := h.map A.Qᵀ
  rwa [Matrix.transpose_transpose,A.diag] at hh


end Coupling

end Subthree.Frob
