import Subthree.ChaosPermutedKernel

/-! After normalization each summand in the Wick covariance is a contraction. -/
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

def pairMatrix (v : I → A → K) (P : Matrix K K ℝ) (m : Matching (A ⊕ A)) :=
  Matrix.of fun i j => weight (across P (v i) (v j)) m

omit [Fintype I] [DecidableEq A] [DecidableEq I] [Fintype K] [DecidableEq K] in
lemma pairMatrix_zero (v : I → A → K) (hp : Pᵀ = P)
    {a b : A} (h : m.val (.inl a) = .inl b) : pairMatrix v P m = 0 := by
  ext i j
  exact internal_zero hp (v i) (v j) h

omit [DecidableEq I] in
lemma scaled_pair (hv : Function.Injective v) (hp : Pᵀ = P) (hq : Op Q 1)
    (he : ∀ i (u : A → K), r * (∏ a, P (v i a) (u a)) = ∏ a, Q (v i a) (u a))
    (m : Matching (A ⊕ A)) :
    Op (r • pairMatrix v P m) 1 := by
  rcases pairing_dichotomy m with ⟨_,_,h⟩|⟨σ,h⟩
  · rw [pairMatrix_zero v hp h,smul_zero]
    intro _ _ X
    rw [Matrix.zero_mul,norm_zero,one_mul]
    exact norm_nonneg _
  have hh : r • pairMatrix v P m = Matrix.of (fun i j => ∏ a, Q (v i a) (v j (σ a))) := by
    ext i j
    rw [Matrix.smul_apply,smul_eq_mul,pairMatrix,Matrix.of_apply,permutation_weight hp _ _ h]
    exact he i (fun a => v j (σ a))
  rw [hh]
  intro _ _ X
  exact permuted_unit hv hq σ X


end Chaos

end Subthree.Frob.Residual.Retain
