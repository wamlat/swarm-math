import Subthree.RootedWeightedTest

/-! A difference of products is controlled separately in the two factors. -/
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
variable {P Q L : Level W} {t : Q.Label → P.Label} {a b c d M N ε : ℝ}
variable {H F G : Table W}

variable {V : P.Label → P.Label → ℝ}

lemma product_test (μ : ∀ i, Weights (W i)) (hv : ∀ i j, |V i j| ≤ 1)
    (R S L D : P.Label → P.Label → ℝ) :
    |test μ P V (fun i j => R i j * S i j) - test μ P V (fun i j => L i j * D i j)| ≤
      √(square μ P (fun i j => R i j - L i j) * square μ P S) +
      √(square μ P (fun i j => S i j - D i j) * square μ P L) := by
  have he : test μ P V (fun i j => R i j * S i j) - test μ P V (fun i j => L i j * D i j) =
      test μ P V (fun i j => (R i j - L i j) * S i j) +
      test μ P V (fun i j => (S i j - D i j) * L i j) := by
    simp only [test,Weights.avg,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add (Real.le_sqrt_of_sq_le ?_)
    (Real.le_sqrt_of_sq_le ?_))
  · rw [sq_abs]
    exact weighted_test hv _ _
  rw [sq_abs]
  exact weighted_test hv _ _

end Subthree.Frob.Tensor.Rooted
