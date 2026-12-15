import Subthree.GrowthPrefix

/-! A first-crossing estimate on an arbitrary ordered subset of the long list. -/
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

lemma growth (hj : Function.Injective j) {z : Finset (Fin k) → ℝ}
    (hz : z ∅ ≤ 1) (ha : 0 ≤ a) (hk : k*a ≤ 1)
    (hs : ∀ r, z (before j r) ≤ 2 →
      z (insert r (before j r)) ≤ z (before j r) + a) :
    z univ ≤ 1+k*a := by
  suffices h : ∀ S, Initial j S → z S ≤ 1+S.card*a by
    simpa only [card_univ,Fintype.card_fin] using h univ (fun _ _ => subset_univ _)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hS
    rcases S.eq_empty_or_nonempty with he|he
    · simpa [he] using hz
    obtain ⟨r,hr⟩ := last_step hj hS he
    have hn : r ∉ before j r := fun h => (lt_irrefl _ (mem_before.mp h))
    have hp := ih (before j r) (by rw [hr]; exact ssubset_insert hn) (initial_before j r)
    have hh := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((card_le_univ (before j r)).trans_eq (Fintype.card_fin _))) ha).trans hk
    have ht := hs r (by linarith only [hp,hh])
    rw [hr,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one]
    linarith only [ht,hp]

lemma crossing (hj : Function.Injective j) {z : Finset (Fin k) → ℝ}
    (hz : z ∅ ≤ 1) (ha : 0 ≤ a) (hk : k*a ≤ 1) (he : 1+k*a < z univ) :
    ∃ r, z (before j r) ≤ 2 ∧ z (before j r)+a < z (insert r (before j r)) := by
  by_contra! h
  exact (not_lt_of_ge (growth hj hz ha hk h)) he


end Growth

end Subthree
