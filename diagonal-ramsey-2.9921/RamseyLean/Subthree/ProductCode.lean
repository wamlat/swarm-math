import Subthree.ProductSeries

/-! A sum of coordinate costs under a product law has the expected total cost. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Coupling
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {a b c d t s ℓ r : ℝ}
  {p q : I → ℝ} {f g : J → ℝ}
  {M R S X Y Z : Matrix W W ℝ} {u v : Vec W}

lemma product_single (f g : I → ℕ → ℝ) (s : I → ℝ)
    (h : ∀ i, HasSum (f i) 1) (h' : ∀ i, HasSum (fun k => f i k*g i k) (s i))
    (i : I) : HasSum (fun k : I → ℕ => (∏ j, f j (k j))*g i (k i)) (s i) := by
  classical
  let F j m := f j m*(if j = i then g j m else 1)
  let a j := if j = i then s j else 1
  have hh (j : I) : HasSum (F j) (a j) := by
    by_cases hj : j = i
    · subst j
      simpa [F,a] using h' i
    simpa [F,a,hj] using h j
  have he := product_series F a hh
  simp only [F,prod_mul_distrib] at he
  simpa [a] using he

lemma product_code (f g : I → ℕ → ℝ) (s : I → ℝ)
    (h : ∀ i, HasSum (f i) 1) (h' : ∀ i, HasSum (fun k => f i k*g i k) (s i)) :
    HasSum (fun k : I → ℕ => (∏ j, f j (k j))*(∑ j, g j (k j))) (∑ i, s i) := by
  simp only [mul_sum]
  exact hasSum_sum (f := fun i (k : I → ℕ) => (∏ j, f j (k j))*g i (k i))
    fun i _ => product_single f g s h h' i


end Coupling

end Subthree.Frob
