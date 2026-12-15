import Subthree.EntropyRoot

/-! Compare regularized entropies in different eigenbases without simultaneous diagonalization. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Ent
variable {V : Type} [Fintype V] {μ ν ρ σ θ : Weights V}
  {T B : ℝ} {f g : V → ℝ} {Ψ : Weights V → ℝ} {G : Weights V → V → ℝ}

open Frob Tensor Residual
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] {z : V → Vec I} {C : ℝ}

open _root_.Matrix Quad
variable [DecidableEq I] {a b x y k : ℝ} {A P Q : Matrix I I ℝ}

lemma entropy_gram (q r : Axes I) {d e : I → ℝ}
    (hd : ∀ i, 0 ≤ d i) (he : ∀ j, 0 ≤ e j) (ha : 0 < a) :
    ‖q.mat (fun i => √(d i+a)) - r.mat (fun j => √(e j+a))‖^2 ≤
      ⟪q.mat (fun i => phi a (d i)) - r.mat (fun j => phi a (e j)),(1 : Matrix I I ℝ)⟫ -
      ⟪q.mat d - r.mat e,r.mat (fun j => dphi a (e j))⟫ := by
  rw [← q.ortho.transpose.norm_left,
    ← r.ortho.norm_right (q.Qᵀ * _),norm_square,
    ← orth_both q.ortho r.ortho _ 1,
    ← orth_both q.ortho r.ortho (q.mat d - r.mat e),inner_entries,inner_entries,
    Matrix.mul_one, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro j _
  rw [Axes.change,Axes.change,Axes.change,
    Matrix.mul_assoc q.Qᵀ (r.mat _),r.right,← Matrix.mul_assoc,Matrix.mul_diagonal,mul_pow]
  exact (mul_le_mul_of_nonneg_right (root_phi ha (hd i) (he j)) (sq_nonneg _)).trans_eq
    (by ring)


end Ent

end Subthree
