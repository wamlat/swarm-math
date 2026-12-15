import Subthree.ChaosSelection

/-! One permuted product restricted to a family of distinct coordinate words has operator norm at most one. -/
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
open MeasureTheory Regular
variable {P : Matrix K K ℝ} {m : Matching (A ⊕ A)}
variable {v : I → A → K} {Q : Matrix K K ℝ} {r : ℝ}

omit [DecidableEq I] in
lemma permuted_unit (hv : Function.Injective v) (hp : Op P 1) (σ : Equiv.Perm A) :
    Op (Matrix.of fun i j => ∏ a, P (v i a) (v j (σ a))) 1 := by
  let w (i : I) (a : A) := v i (σ a)
  have hw : Function.Injective w := by
    intro i j he
    apply hv
    funext a
    obtain ⟨b,rfl⟩ := σ.surjective a
    exact congrFun he b
  have ht : Op (amplify A P) 1 := by
    intro _ _ X
    simpa only [one_pow] using amplify_op A hp zero_le_one X
  intro _ _ X
  exact select_unit hv hw ht X


end Chaos

end Subthree.Frob.Residual.Retain
