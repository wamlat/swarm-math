import Subthree.PointReplace

/-! Invert one more coordinate, keeping the other coordinates as nonnegative weights. -/
noncomputable section
namespace Subthree.Poisson
open Real Filter Finset MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω A J : Type} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω} {N : A → Ω → ℕ}
variable {M : J → Ω → ℕ} {S : Finset J} {j : J}
variable {g : J → ℕ → ℝ} {b : J → ℝ}

lemma HybridLaw.insert (h : HybridLaw μ M g b S) (hj : j ∉ S)
    (hg : ∀ a n, 0 ≤ g a n) (ht : Replaces μ (M j) (meanCount μ M j) (g j) (b j)) :
    HybridLaw μ M g b (insert j S) := by
  intro m
  let w (ω : Ω) := otherFactors j S (testRows M g ω) (factorialRows M ω) m
  let c := otherFactors j S b (fun a k => meanCount μ M a ^ k) m
  have hw (ω) : 0 ≤ w ω := by
    apply prod_nonneg
    intro a _
    split
    · exact hg a _
    exact Nat.cast_nonneg _
  have he : WeightedMoments μ (M j) w (meanCount μ M j) c := by
    intro k
    simpa only [hybrid_order hj] using! h (Function.update m j k)
  simpa only [hybrid_insert] using! ht w c he hw

theorem factorials.tests (h : factorials μ M) (hg : ∀ a n, 0 ≤ g a n)
    (ht : ∀ j, Replaces μ (M j) (meanCount μ M j) (g j) (b j)) :
    Integrable (fun ω => ∏ j, g j (M j ω)) μ ∧
    (∫ ω, ∏ j, g j (M j ω) ∂μ) = ∏ j, b j := by
  have he (S) : HybridLaw μ M g b S := by
    induction S using Finset.induction_on with
    | empty => exact h.start g b
    | insert j _ hj ih => exact ih.insert hj hg (ht j)
  simpa only [hybrid,mem_univ,ite_true,testRows] using he univ 0

end Subthree.Poisson
