import Subthree.SplitEvaluation

/-! Permuting coordinates preserves the Hilbert norm. When the set of
slots is a singleton, pulling back a word recovers its original vector. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
namespace Tensor

def pull (e : I ≃ J) (x : Vec J) : Vec I := vec fun i => x (e i) ()

lemma pull_inner (e : I ≃ J) (x y : Vec J) : ⟪pull e x,pull e y⟫ = ⟪x,y⟫ := by
  rw [entries,entries,← e.sum_comp]
  rfl

lemma pull_norm (e : I ≃ J) (x : Vec J) : ‖pull e x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq,pull_inner]

omit [Fintype I] in
lemma pull_one (A : Type) [Fintype A] [Unique A] (x : Vec I) :
    pull (Equiv.funUnique A I).symm (word (fun _ : A => x)) = x := by
  ext i
  change (∏ _ : A, x i ()) = x i ()
  exact Fintype.prod_unique _

end Tensor
end Subthree.Frob
