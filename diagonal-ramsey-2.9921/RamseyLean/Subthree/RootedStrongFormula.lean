import Subthree.RootedStrong

/-! Mean absolute convergence of the moment recursion on the finite observations themselves. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable {K : ℕ → Type} [∀ i, Fintype (K i)] {W : ℕ → Type} [∀ i, Fintype (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
open Cells
variable (X Y : Side μ I A) (e : B ⊕ C ≃ A) (T S : Event W) (P : Level W)

omit [Fintype A] [DecidableEq A] in
theorem contribution_approx : Approximated μ (contribution X Y e) :=
  product_approx (cumulant_regular _ _) (moment_regular _ _)

theorem recurrence (a : A) :
    Tendsto (magnitude μ (remainderTable X Y a)) atTop (𝓝 0) := by
  apply (weak_remainder X Y a).strong
  apply (moment_consistent X Y).approximated.sub
  exact approx_sum (fun p => contribution X Y (Equiv.sumCompl p)) (choices a)
    (fun _ => contribution_approx X Y _)

theorem mean_error (a : A) :
    Tendsto (fun Q : Level W => (Q.law μ).avg fun i j =>
      |momentCell X Y Q i j -
        ∑ p ∈ choices a, cumulantCell (X.left (Equiv.sumCompl p)) (Y.left (Equiv.sumCompl p)) Q i j *
          momentCell (X.right (Equiv.sumCompl p)) (Y.right (Equiv.sumCompl p)) Q i j|) atTop
      (𝓝 0) := recurrence X Y a

end Subthree.Frob.Tensor.Rooted
