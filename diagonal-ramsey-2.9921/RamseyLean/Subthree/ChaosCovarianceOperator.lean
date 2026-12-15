import Subthree.ChaosScaledPair

/-! Uniform operator bound on the restricted Wick covariance after rescaling. The constant depends only on the slot set. -/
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

def selectedMoment (v : I → A → K) (P : Matrix K K ℝ) :=
  Matrix.of fun i j => paired (across P (v i) (v j))

def crossCount (A : Type) [Fintype A] [DecidableEq A] : ℝ := Fintype.card (Matching (A ⊕ A))

omit [DecidableEq I] in
theorem wick_operator (hv : Function.Injective v) (hp : Pᵀ = P) (hq : Op Q 1)
    (he : ∀ i (u : A → K), r * (∏ a, P (v i a) (u a)) = ∏ a, Q (v i a) (u a)) :
    Op (r • selectedMoment v P) (crossCount A) := by
  have hh : selectedMoment v P = ∑ m, pairMatrix v P m := by
    ext i j
    rw [Matrix.sum_apply]
    rfl
  intro _ _ X
  rw [hh,Finset.smul_sum,Matrix.sum_mul]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun m _ => scaled_pair hv hp hq he m X).trans_eq
  rw [one_mul,sum_const,card_univ,nsmul_eq_mul]
  rfl


end Chaos

end Subthree.Frob.Residual.Retain
