import Subthree.AdjointSquare

/-! Direct control of the positive part of the adjoint, including
arbitrarily rare labels. No division by the label probability occurs. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset
variable {W V Z I : Type} [Fintype W] [Fintype V] [Fintype Z] [Fintype I]
  {μ : Weights W} {ν : Weights V} {γ : Weights Z} {L : W → V → ℝ}
  {f : W → ℝ} {g : V → ℝ} {b : ℝ}

def negCost (b C N : ℝ) := 4*(2*b^2+(2*b*log N*C)^2)

lemma negCost_nn (b C N : ℝ) : 0 ≤ negCost b C N := by
  unfold negCost
  positivity

lemma positive_square (x : ℝ) : x * max x 0 = max x 0 ^ 2 := by
  rcases le_total x 0 with h|h
  · simp [max_eq_right h]
  rw [max_eq_left h,sq]

theorem ProductBound.adjoint_positive (h : ProductBound μ ν L b) (hf : ∀ i, 0 ≤ f i)
    (ho : ∀ i, f i ≤ 1) {N C : ℝ} (hn : 1 ≤ N) (hm : μ.mean f ≤ C/N) :
    ν.mean (fun y => max (adjoint μ L f y) 0 ^ 2) ≤ negCost b C N / N^2 := by
  let z (y : V) := max (adjoint μ L f y) 0
  have hz (y : V) : 0 ≤ z y := le_max_right _ _
  have hh := h.absorb hf ho hz (by positivity : 0 < N)
  have he (y : V) : adjoint μ L f y * z y = z y^2 := positive_square _
  simp only [he] at hh
  have hb := h.pos
  have hl := Real.log_nonneg hn
  have hm' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*b*log N)) (ν.mean_nonneg hz)
  let x := 2*b*log N*(C/N)
  have hv : negCost b C N / N^2 = 4*(2*b^2/N^2+x^2) := by
    unfold negCost x
    field_simp
  rw [hv]
  change ν.mean (fun y => z y^2) ≤ _
  change _ ≤ x*ν.mean z at hm'
  linarith only [hh,hm',Mixed.sq_mean ν z,sq_nonneg (ν.mean z - 2*x)]

end Subthree.Ent
