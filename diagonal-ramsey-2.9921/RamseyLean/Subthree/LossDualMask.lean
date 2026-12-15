import Subthree.LossDualSum

/-! For each position bound the whole column sum by a maximizing column, and localize the signed bound to those choices. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Weighted Filter Frob
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f g : W → I → ℝ}
  {a b : I → Finset V} {r B δ C D : ℝ} {n k m : ℕ}
variable {u v : W → I → ℝ} {K H : I → W → W → ℝ} {d : ℝ}

lemma FactorBound.masked_sum (h : FactorBound μ f g K d) (hc : 0 < C) (hr : 0 < r)
    (hf : ∀ i l, 0 ≤ f i l) (hg : ∀ i l, 0 ≤ g i l) (hl : ∀ i y, |L i y| ≤ C)
    (hD : 0 ≤ D) (ha : ∀ l, ES.mass ν (a l) ≤ D) :
    |onHits μ f g (fun l i j => K l i j * removed ν L r a l i j)| ≤
      D / r * (d * C^2) := by
  have hv : (univ : Finset V).Nonempty := by
    by_contra! hz
    have ht := ν.total
    rw [hz,sum_empty] at ht
    exact zero_ne_one ht
  choose y _ hy using fun l => exists_max_image univ (fun z => |columnPair μ f g K L l z|) hv
  rw [hit_removed]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.column hc hf hg hl y) (div_nonneg hD hr.le))
  rw [mul_sum]
  apply sum_le_sum
  intro l _
  change |(∑ z ∈ a l, ν.mass z * columnPair μ f g K L l z)/r| ≤
    D/r * |columnPair μ f g K L l (y l)|
  rw [abs_div,abs_of_pos hr,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hr.le
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ha l) (abs_nonneg _))
  rw [ES.mass,sum_mul]
  refine sum_le_sum fun z _ => ?_
  rw [abs_mul,abs_of_nonneg (ν.nonneg _)]
  exact mul_le_mul_of_nonneg_left (hy _ z (mem_univ _)) (ν.nonneg _)

end Subthree.Labels
