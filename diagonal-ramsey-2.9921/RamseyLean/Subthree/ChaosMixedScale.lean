import Subthree.ChaosMixedSlots

/-! Pull out the normalization from each row of a permuted product, even when the permutation exchanges blocks. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor Wick
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B D K I J S T : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype K]
  [Fintype I] [Fintype J] [Fintype S] [Fintype T] [DecidableEq A] [DecidableEq B]
  [DecidableEq D] [DecidableEq K] [DecidableEq I] [DecidableEq J]
  {c d : A → A → ℝ}
variable {p q : ℕ} {P : Matrix I I ℝ} {Q : Matrix J J ℝ} {n : ℝ}

def scaledCov (P : Matrix I I ℝ) (Q : Matrix J J ℝ) (n : ℝ) :=
  diagonalMap ((√n)⁻¹ • P) (n⁻¹ • Q)

omit [DecidableEq I] [DecidableEq J] in
lemma scaledCov_symm (hp : IsProj P) (hq : IsProj Q) (n : ℝ) :
    (scaledCov P Q n)ᵀ = scaledCov P Q n := by
  simp only [scaledCov,diagonalMap,Matrix.fromBlocks_transpose,Matrix.transpose_zero,
    Matrix.transpose_smul,hp.symm,hq.symm]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma scale_entry (hn : 0 < n) (P : Matrix I I ℝ) (Q : Matrix J J ℝ)
    (v : Arguments I J p q) (a : Indices p q) (u : I ⊕ J) :
    slotScale n a * scaledCov P Q n (coordinates v a) u =
      diagonalMap P Q (coordinates v a) u := by
  have hs := (Real.sqrt_pos.mpr hn).ne'
  rcases a with a|⟨_|_,a⟩ <;> cases u <;>
    simp [slotScale,scaledCov,coordinates,diagonalMap,hs,hn.ne']

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma scale_kernel (hn : 0 < n) (P : Matrix I I ℝ) (Q : Matrix J J ℝ)
    (v : Arguments I J p q) (u : Indices p q → I ⊕ J) :
    n^(p+q) * (∏ a, scaledCov P Q n (coordinates v a) (u a)) =
      ∏ a, diagonalMap P Q (coordinates v a) (u a) := by
  rw [← scale_product hn.le,← prod_mul_distrib]
  exact prod_congr rfl fun _ _ => scale_entry hn _ _ _ _ _


end Chaos

end Subthree.Frob.Residual.Retain
