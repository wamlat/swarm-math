import Subthree.LossUnionMass

/-! When adding one new set, the absolute error is bounded by its total intersections with preceding sets. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {f g : W → I → ℝ} {L : W → V → ℝ}
  {a : I → Finset V} {n k m r : ℕ} {C D B b δ η d H : ℝ}
  {G : I → I → Prop} {u : V → I → ℝ} {w : W × W}
variable [DecidableEq V] {U : Finset I} {t : ℝ}

omit [Fintype I] [Fintype W] in
lemma union_step (hL : ∀ i y, |L i y| ≤ B*n) (hB : 0 ≤ B) (hn : 0 < (n:ℝ))
    (ht : (n:ℝ) ≤ t) {S : Finset V} (h : ∀ j ∈ U, ES.mass ν (S ∩ a j) * n ≤ H)
    (x y : W) :
    |masked ν L t (S ∩ U.biUnion a) x y| ≤ B^2 * (U.card * H) := by
  rw [inter_biUnion]
  exact masked_of_mass hL hB hn ht (union_mass h) _ _

lemma union_step_real {x y : ℝ} (h : |x| ≤ B^2 * ((n:ℝ)^2 * H))
    (hy : |y| ≤ B^2 * (n * H)) (hh : 0 ≤ H) :
    |x-y| ≤ B^2 * (((n:ℝ)+1)^2 * H) := by
  apply (abs_sub _ _).trans
  apply (add_le_add h hy).trans
  rw [← mul_add,← add_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by nlinarith only [Nat.cast_nonneg (α := ℝ) n]) hh) (sq_nonneg _)

end Subthree.Labels
