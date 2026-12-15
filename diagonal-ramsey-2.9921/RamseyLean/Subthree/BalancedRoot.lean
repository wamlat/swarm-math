import Subthree.SpectralScore

/-! The squared entries of a symmetric matrix with the required row norms give a coupling. -/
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

structure Balanced (μ : Weights W) (R : Matrix W W ℝ) : Prop where
  symm : Rᵀ = R
  row : ∀ i, ∑ j, R i j^2 = μ.mass i

def joint (R : Matrix W W ℝ) (p : W × W) := R p.1 p.2 ^ 2
def independent (μ : Weights W) (p : W × W) := μ.mass p.1 * μ.mass p.2

lemma Balanced.flip (h : Balanced μ R) (i j : W) : R i j = R j i := by
  rw [← Matrix.transpose_apply R j i,h.symm]

lemma Balanced.col (h : Balanced μ R) (j : W) : ∑ i, R i j^2 = μ.mass j := by
  simp_rw [fun i => h.flip i j]
  exact h.row j

lemma Balanced.compatible (h : Balanced μ R) : Compatible (joint R) (independent μ) := by
  refine ⟨fun i => sq_nonneg _,?_⟩
  rintro ⟨i,j⟩ hi
  change 0 < R i j^2 at hi
  unfold independent
  exact mul_pos (hi.trans_le ((single_le_sum (f := fun j => R i j^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)).trans_eq (h.row i)))
    (hi.trans_le ((single_le_sum (f := fun i => R i j^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)).trans_eq (h.col j)))

lemma Balanced.total (h : Balanced μ R) : ∑ i, joint R i = 1 := by
  simp only [Fintype.sum_prod_type,joint,h.row,μ.total]

def coupling (h : Balanced μ R) : Weights (W × W) :=
  ⟨joint R,fun _ => sq_nonneg _,h.total⟩


end Coupling

end Subthree.Frob
