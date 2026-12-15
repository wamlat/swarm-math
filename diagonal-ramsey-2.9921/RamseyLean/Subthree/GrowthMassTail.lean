import Subthree.GrowthStepTail

/-! Sum the conditional tail bounds at the first crossing. The bound for a short product depends on the number of chosen indices. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Growth
variable {W V Z : Type} [Fintype W] [Fintype V] [Fintype Z]
  {μ σ : Weights W} {ν : Weights V}
  {f : W → ℝ} {g J : V → ℝ} {X L : W → V → ℝ} {label : V → Z}
  {u δ c h P a b K t n : ℝ}

open Sampling
variable {N k : ℕ} {j : Fin k → Fin N} {r : Fin k}
  {π₀ : Weights (Fin N → W)} {D B : ℝ}

theorem mass_tail (H : Ent.Restricted μ ν L u δ c)
    (hp : Process π₀ μ D) (hg : Pattern.UnitTest g) (hB : 0 ≤ B)
    (hx : ∀ i y, X i y ∈ Set.Icc (0:ℝ) B) (hD : 0 ≤ D)
    (hn : 0 < n) (hX : Tilt L X n) (hb : 0 ≤ b)
    (hj : Function.Injective j) (hk : k*shift u δ c D B b k n ≤ 1) :
    π₀.mean (fun v => hit (1+k*shift u δ c D B b k n < massAt ν g X j v univ)) ≤
      k*(3*exp (-b)) := by
  have hz (v) : massAt ν g X j v ∅ ≤ 1 := by
    unfold massAt partialColumn
    simp only [prod_empty,mul_one]
    exact ν.mean_le fun y => (hg y).2
  have ha : 0 ≤ shift u δ c D B b k n :=
    div_nonneg (cutoff_nn H hD (mul_nonneg hB (Nat.cast_nonneg _)) hb) hn.le
  have he (v) : 1+k*shift u δ c D B b k n < massAt ν g X j v univ →
      ∃ r, high ν g X j (shift u δ c D B b k n) r v := crossing hj (hz v) ha hk
  apply (π₀.mean_mono fun v => hit_union (he v)).trans
  rw [Labels.mean_fin]
  apply (sum_le_sum (s := univ) fun r _ => step_tail H hp hg hB hx hn hX hb j r).trans_eq
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]


end Growth

end Subthree
