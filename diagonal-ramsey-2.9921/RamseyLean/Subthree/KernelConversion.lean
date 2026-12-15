import Subthree.RunCountTests

/-! Convert a weighted overlap matrix back to the original vertex
coordinates. Positive semidefiniteness is preserved by congruence. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Signs
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {R : W → V → ℝ} {X : Matrix W I ℝ}
  {s a b c d u η : ℝ}

def decode (μ : Weights W) (ν : Weights V) (X : Matrix W V ℝ) (i : W) (y : V) :=
  X i y / (√(μ.mass i)*√(ν.mass y))

lemma encode_decode (hm : ∀ i, 0 < μ.mass i) (hn : ∀ y, 0 < ν.mass y)
    (X : Matrix W V ℝ) : encode μ ν (decode μ ν X) = X := by
  ext i y
  exact mul_div_cancel₀ _ (mul_pos (Real.sqrt_pos_of_pos (hm i)) (Real.sqrt_pos_of_pos (hn y))).ne'

lemma decode_encode (hm : ∀ i, 0 < μ.mass i) (hn : ∀ y, 0 < ν.mass y)
    (R : W → V → ℝ) : decode μ ν (encode μ ν R) = R := by
  funext i y
  exact mul_div_cancel_left₀ _ (mul_pos (Real.sqrt_pos_of_pos (hm i)) (Real.sqrt_pos_of_pos (hn y))).ne'

lemma decode_add (μ : Weights W) (ν : Weights V) (X Y : Matrix W V ℝ) :
    decode μ ν (X+Y) = fun i y => decode μ ν X i y + decode μ ν Y i y := by
  funext i y
  exact add_div _ _ _

lemma decode_pos (μ : Weights W) {A : Matrix W W ℝ} (h : A.PosSemidef) :
    (Matrix.of (decode μ μ A)).PosSemidef := by
  classical
  let D := Matrix.diagonal fun i => (√(μ.mass i))⁻¹
  have he : Matrix.of (decode μ μ A) = D * A * Dᴴ := by
    ext i j
    simp only [D,Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.diagonal_transpose,
      Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.of_apply,decode,div_eq_mul_inv,
      mul_inv]
    ring
  rw [he]
  exact h.mul_mul_conjTranspose_same _

end Subthree.Frob
