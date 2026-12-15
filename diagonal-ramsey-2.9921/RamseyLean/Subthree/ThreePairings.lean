import Subthree.CovarianceMoment

/-! The three four-slot layouts after flattening. The within-side
layout has trace norm bounded by the product of two Frobenius norms. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {x y : W → Vec I} {n m k : ℕ} {K₁ K₂ C D : ℝ}

def vectorize (M : Matrix I I ℝ) : Vec (I × I) := Tensor.vec fun p => M p.1 p.2

def withinPair (M N : Matrix I I ℝ) := vectorize M * (vectorize N)ᵀ

lemma vectorize_norm (M : Matrix I I ℝ) : ‖vectorize M‖ = ‖M‖ :=
  (flat_norm (Equiv.refl _) (vectorize M)).symm

lemma within_cost (M N : Matrix I I ℝ) :
    nuclear (withinPair M N) ≤ ‖M‖ * ‖N‖ := by
  simpa only [withinPair,vectorize_norm] using factor_nuclear (vectorize M) (vectorize N)

omit [Fintype I] in
lemma within_entry (M N : Matrix I I ℝ) (a b c d : I) :
    withinPair M N (a,b) (c,d) = M a b * N c d := by
  simp [withinPair,vectorize,Tensor.vec,Matrix.mul_apply]

omit [Fintype I] in
lemma scale_kron (M N : Matrix I I ℝ) (n : ℕ) :
    (n:ℝ) • kron M N = kron (√(n:ℝ) • M) (√(n:ℝ) • N) := by
  change (n:ℝ) • Matrix.kroneckerMap (· * ·) M N =
    Matrix.kroneckerMap (· * ·) (√(n:ℝ) • M) (√(n:ℝ) • N)
  rw [Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,Real.mul_self_sqrt (Nat.cast_nonneg _)]

end Quad
end Subthree.Frob
