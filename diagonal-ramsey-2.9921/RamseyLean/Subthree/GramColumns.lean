import Subthree.GramFactor

/-! Column realizations of positive kernels and simultaneous contractions. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

def columns (x : W → Vec I) : Matrix I W ℝ := Matrix.of fun a i => x i a ()

omit [Fintype W] in
lemma columns_gram (x : W → Vec I) : (columns x)ᵀ*columns x = Matrix.of (kernel x) := by
  ext i j
  rw [Matrix.of_apply,kernel,entries]
  rfl

lemma kernel_positive (x : W → Vec I) : (Matrix.of (kernel x)).PosSemidef := by
  rw [← columns_gram]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (columns x)

lemma realize (h : (Matrix.of R).PosSemidef) : ∃ z : W → Vec W, kernel z = R := by
  obtain ⟨q⟩ := positive_root h
  let z := fun i => vec (fun a => q.S a i)
  have he : (columns z)ᵀ * columns z = Matrix.of R := q.gram
  rw [columns_gram] at he
  exact ⟨z, congrArg (fun A : Matrix W W ℝ => fun i j => A i j) he⟩

theorem contraction (h : (Matrix.of (kernel x) - Matrix.of (kernel y)).PosSemidef) :
    ∃ M : Matrix J I ℝ, Op M 1 ∧ ∀ i, M*x i = y i := by
  rw [← columns_gram,← columns_gram] at h
  obtain ⟨M,ho,he⟩ := gram_factor h
  refine ⟨M,ho,fun i => ?_⟩
  ext a b
  cases b
  exact congrArg (fun A : Matrix J W ℝ => A a i) he


end Residual

end Subthree.Frob
