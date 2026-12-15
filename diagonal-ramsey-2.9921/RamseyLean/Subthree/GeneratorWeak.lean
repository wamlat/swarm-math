import Subthree.TruncatedProducts

/-! Truncated products are bounded and tend weakly to the projected
product, with the same sequence of cutoffs in both factors. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

lemma op_product {A : Matrix I J ℝ} {B : Matrix J K ℝ} {a b t : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) (h : Op A (a/√t)) (g : Op B (b/√t)) :
    Op (A*B) (a*b/t) := by
  intro L _ X
  have he := Op.trans h (by positivity) g X
  rwa [div_mul_div_comm,Real.mul_self_sqrt ht] at he

end Subthree.Frob
end
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Generator
variable (A : Generator I J n) (B : Generator K J n)

lemma paired_ops (m : ℕ) : image (A.paired B m) ∈ ops n I K := by
  have hp := level_pos m
  refine ⟨level m*level m,by positivity,A.paired B m,rfl,Eventually.of_forall fun i => ?_⟩
  exact op_product hp.le (Nat.cast_nonneg _) (A.truncated m i)
    (Op.transpose (B.truncated m i) (by positivity))

theorem paired_weak (hn : Tendsto n U atTop) (w : Space (Mats I K)) :
    Tendsto (fun m => ⟪image (A.paired B m),w⟫) atTop (𝓝 ⟪project n (image (A.pair B)),w⟫) := by
  have he : ∀ m, ‖image (A.paired B m)‖ ≤ √(A.C*B.C) :=
    fun m => (A.trunc m).pair_bound (B.trunc m)
  exact ((A.product_trace B hn).weak he w).congr' (Eventually.of_forall fun m =>
    congrArg (fun z => ⟪z,w⟫) (project_ops (A.paired_ops B m)))

end Generator
end Subthree.Frob
