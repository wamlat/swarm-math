import Subthree.GrowthCrossing

/-! A prefix product is a past-dependent column test with a deterministic exponential bound. -/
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

def partialColumn (g : V → ℝ) (X : W → V → ℝ) (j : Fin k → Fin N)
    (S : Finset (Fin k)) (v : Fin N → W) (y : V) := g y * ∏ t ∈ S, X (v (j t)) y

def massAt (ν : Weights V) (g : V → ℝ) (X : W → V → ℝ) (j : Fin k → Fin N)
    (v : Fin N → W) (S : Finset (Fin k)) := ν.mean (partialColumn g X j S v)

omit [Fintype W] [Fintype V] in
lemma earlier (g : V → ℝ) (X : W → V → ℝ) (j : Fin k → Fin N) (r : Fin k) :
    Past (j r) (partialColumn g X j (before j r)) := by
  intro v w h
  funext y
  unfold partialColumn
  congr 1
  exact prod_congr rfl fun t ht => by rw [h _ (mem_before.mp ht)]

omit [Fintype W] in
lemma mass_step (ν : Weights V) (g : V → ℝ) (X : W → V → ℝ) (j : Fin k → Fin N)
    (v : Fin N → W) (r : Fin k) :
    massAt ν g X j v (insert r (before j r)) =
      total ν (partialColumn g X j (before j r) v) X (v (j r)) := by
  have hn : r ∉ before j r := fun h => lt_irrefl _ (mem_before.mp h)
  apply Ent.eq_mean
  intro y _
  rw [partialColumn,partialColumn,prod_insert hn]
  ring

omit [Fintype W] [Fintype V] in
lemma column_range (hg : Pattern.UnitTest g) (hB : 0 ≤ B)
    (hx : ∀ i y, X i y ∈ Set.Icc (0:ℝ) B) (j : Fin k → Fin N) (S : Finset (Fin k))
    (v : Fin N → W) (y : V) :
    partialColumn g X j S v y ∈ Set.Icc (0:ℝ) (exp (B*k)) := by
  have hn (t : Fin k) (_ : t ∈ S) : 0 ≤ X (v (j t)) y := (hx _ _).1
  refine ⟨mul_nonneg (hg y).1 (prod_nonneg hn),?_⟩
  apply (mul_le_of_le_one_left (prod_nonneg hn) (hg y).2).trans
  have hh : B ≤ exp B := by linarith only [Real.add_one_le_exp B]
  apply (prod_le_prod₀ hn fun _ _ => (hx _ _).2.trans hh).trans
  rw [prod_const,← exp_nat_mul,mul_comm B,exp_le_exp]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_univ S).trans_eq
    (Fintype.card_fin _))) hB


end Growth

end Subthree
