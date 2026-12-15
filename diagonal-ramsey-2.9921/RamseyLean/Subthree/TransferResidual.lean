import Subthree.GeneratorKernel

/-! The image of the residual vanishes when the operator and its
adjoint transport the two subspaces in opposite directions. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Multiplier

structure Transport (B : Multiplier I K) (M : Submodule ℝ (Space (Mats I J)))
    (N : Submodule ℝ (Space (Mats K J))) : Prop where
  row : ∀ x ∈ M, (B.adj.left J).lift x ∈ N
  col : ∀ y ∈ N, (B.left J).lift y ∈ M

variable {B : Multiplier I K} {M : Submodule ℝ (Space (Mats I J))}
  {N : Submodule ℝ (Space (Mats K J))} [CompleteSpace ↥M]

theorem Transport.residual (t : B.Transport M N) {x : Space (Mats I J)}
    (hx : (B.adj.left J).lift x ∈ N) :
    (B.adj.left J).lift (x-M.starProjection x) = 0 := by
  have hy : (B.adj.left J).lift (x-M.starProjection x) ∈ N := by
    rw [map_sub]
    exact N.sub_mem hx (t.row _ (M.orthogonalProjectionOnto x).property)
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [← B.left_adjoint,real_inner_comm]
  exact Submodule.starProjection_inner_eq_zero _ _ (t.col _ hy)

end Multiplier

namespace Support
instance span_complete (G : Set (Generator I J n)) : CompleteSpace ↥(span G) :=
  (Submodule.span ℝ (Generator.elem '' G)).isClosed_topologicalClosure.completeSpace_coe
end Support

namespace RowOp
variable {D : RowOp I n} {G : Set (Generator I J n)} {B : Multiplier I K}
  {N : Submodule ℝ (Space (Mats K J))}

theorem extend (hp : D.Positive) (ho : D.elem ∈ (Generator.generated G)ᗮ)
    (h : D.Dominated B) (t : B.Transport (Support.span G) N)
    {x : Space (Mats I J)} (hx : (B.adj.left J).lift x ∈ N) : D.act J x = 0 := by
  let M := Support.span G
  have ha : D.act J (M.starProjection x) = 0 :=
    kills hp ho (M.orthogonalProjectionOnto x).property
  have he := h.bound (x-M.starProjection x)
  rw [t.residual hx,norm_zero,zero_pow (by decide : 2 ≠ 0)] at he
  have hz := annihilate hp he
  rwa [map_sub,ha,sub_zero] at hz

end RowOp
end Subthree.Frob
