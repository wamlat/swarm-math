import Subthree.HeavySeparation

/-! Compare the mean conditional error with the two unconditional word frequencies. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}
variable [DecidableEq W] {z : W → W}

lemma Family.error_le (hf : Family μ u n k C) (z : W → W) (a : Fin d → L) :
    μ.mean (discrepancy μ z u a) ≤ frequency μ u a +
      frequency μ (estimates μ z u) a := by
  let f := monomial u a
  let g := monomial (estimates μ z u) a
  have hp (x : W) : 0 ≤ project μ z f x :=
    (law μ z x).mean_nonneg fun _ => (hf.product_range a _).1
  have hq (x : W) : 0 ≤ g x := ((predicted_family hf z).product_range a _).1
  calc
    _ ≤ μ.mean (fun x => project μ z f x + g x) := by
      apply Weights.mean_mono
      intro x
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hp x),abs_of_nonneg (hq x)])
    _ = _ := by rw [Weights.mean_add,preserve]; rfl

omit [DecidableEq W] [Fintype W] [Fintype L] [Fintype A] in
lemma square_split {p q e z : ℝ} (he : 0 ≤ e) (hz : 0 ≤ z) (hu : e ≤ p+q) :
    e^2 ≤ 2*z*e + 4*((if z ≤ p then p^2 else 0) + (if z ≤ q then q^2 else 0)) := by
  by_cases hp : z ≤ p <;> by_cases hq : z ≤ q <;> simp only [hp,hq,↓reduceIte] <;>
    nlinarith [sq_nonneg (p-q)]

end Subthree.Labels
