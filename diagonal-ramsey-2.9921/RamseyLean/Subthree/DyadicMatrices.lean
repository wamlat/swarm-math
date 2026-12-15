import Subthree.EntropyResponse

/-! Trace and positivity identities for individual outer products in a spectral decomposition. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {n A B K ε t r : ℝ}

variable {R : W → V → ℝ} {f : V → ℝ}

open Ent.Normal
variable [DecidableEq I] {P Q : Matrix I I ℝ} {v : Vec I} {c d : ℝ} {k m : ℕ}

def dyad (v : Vec I) := v * vᵀ

omit [DecidableEq I] in
lemma dyad_pos (v : Vec I) : (dyad v).PosSemidef := by
  simpa only [dyad,Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose v

omit [Fintype I] [DecidableEq I] in
lemma dyad_entry (v : Vec I) (i j : I) : dyad v i j = v i () * v j () := by
  simp [dyad,Matrix.mul_apply]

omit [DecidableEq I] in
lemma dyad_trace (v : Vec I) : (dyad v).trace = ‖v‖^2 := by
  rw [dyad,← inner_trace',real_inner_self_eq_norm_sq]

lemma dyad_norm (v : Vec I) : ‖dyad v‖ = ‖v‖^2 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,dyad,dyad_inner,real_inner_self_eq_norm_sq,pow_two (‖v‖^2)]

def ray (Q : Axes I) (d : I → ℝ) (j : I) :=
  Tensor.vec fun i => Q.Q i j * √(d j)

lemma ray_eq (Q : Axes I) {d : I → ℝ} (j : I) (hj : 0 ≤ d j) :
    dyad (ray Q d j) = Q.mat (fun i => if i = j then d i else 0) := by
  ext a b
  rw [dyad_entry,Axes.mat,Matrix.mul_apply]
  simp only [ray,Tensor.vec,Matrix.of_apply,Matrix.mul_diagonal,Matrix.transpose_apply]
  simp only [mul_ite,ite_mul,mul_zero,zero_mul,sum_ite_eq',mem_univ,ite_true]
  rw [mul_mul_mul_comm,Real.mul_self_sqrt hj]
  ring

lemma ray_trace (Q : Axes I) {d : I → ℝ} (j : I) (hj : 0 ≤ d j) :
    (dyad (ray Q d j)).trace = d j := by
  rw [ray_eq Q j hj,Q.trace]
  simp

end Quad
end Subthree.Frob
