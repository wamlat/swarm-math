import Subthree.PointExponential

/-! Separate the single coordinate being inverted from a product of point tests and falling factorials. -/
noncomputable section
namespace Subthree.Poisson
open Real Filter Finset MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω A J : Type} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω} {N : A → Ω → ℕ}
variable {M : J → Ω → ℕ} {S : Finset J} {j : J}

def hybrid (S : Finset J) (u : J → ℝ) (v : J → ℕ → ℝ) (m : J → ℕ) :=
  ∏ a, if a ∈ S then u a else v a (m a)

def otherFactors (j : J) (S : Finset J) (u : J → ℝ) (v : J → ℕ → ℝ) (m : J → ℕ) :=
  ∏ a ∈ univ.erase j, if a ∈ S then u a else v a (m a)

lemma hybrid_order (hj : j ∉ S) (u : J → ℝ) (v : J → ℕ → ℝ) (m : J → ℕ) (k : ℕ) :
    hybrid S u v (Function.update m j k) = otherFactors j S u v m * v j k := by
  rw [hybrid,← prod_erase_mul _ _ (mem_univ j),ite_eq_right hj,Function.update_self]
  apply congrArg (· * v j k)
  exact prod_congr rfl fun a ha => by rw [Function.update_of_ne (mem_erase.mp ha).1]

lemma hybrid_insert (j : J) (S : Finset J) (u : J → ℝ) (v : J → ℕ → ℝ) (m : J → ℕ) :
    hybrid (insert j S) u v m = otherFactors j S u v m * u j := by
  rw [hybrid,← prod_erase_mul _ _ (mem_univ j),ite_eq_left (mem_insert_self _ _)]
  apply congrArg (· * u j)
  exact prod_congr rfl fun a ha => by simp [(mem_erase.mp ha).1]

end Subthree.Poisson
