import Subthree.WordRectangle

/-! A cubic bound on the number of forbidden ordered pairs makes the omitted predicted mass negligible at every order. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Cells
variable {V : ℕ → Type} [∀ i, Fintype (V i)] {S : Lists V L n}
  {G : ∀ i, L i → L i → Prop}

def cubic (n : ℕ → ℕ) (G : ∀ i, L i → L i → Prop) :=
  ∃ H : ℝ, ∀ᶠ i in U, holes (G i) ≤ H * (n i:ℝ)^3

variable [∀ i, DecidableEq (W i)]

theorem Observation.omitted_zero (Z : Observation R) (hn : Tendsto n U atTop) (hg : cubic n G)
    (d : ℕ) : Tendsto (fun i => massOf (R.μ i) (Z.forecasts.f i) (omitted (G i) d)) U (𝓝 0) := by
  by_cases hd : d < 2
  · simp only [fun i => omitted_single (G i) hd,massOf,sum_empty]
    exact tendsto_const_nhds
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hd)
  obtain ⟨H,hh⟩ := hg
  have hl := ((lightBill_zero R.k e H).comp hn).add
    (Z.forecast_limit hn (show 2 ≤ e+2 by omega))
  rw [add_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => massOf_pos _ _ _)
  filter_upwards [Z.accurate,hh] with i ha hi
  exact ha.fractional.omitted_bound e hi

lemma Observation.error_zero (Z : Observation R) (hn : Tendsto n U atTop) (d : ℕ) :
    Tendsto (fun i => tvSquare (R.μ i) (Z.z i) (R.f i) (n i) d) U (𝓝 0) := by
  rcases lt_or_ge d 2 with hd|hd
  · simp only [fun i => tvSquare_single (n := n i) (R.μ i) (Z.z i) (R.f i) hd]
    exact tendsto_const_nhds
  exact Z.separated_error hn hd

end Subthree.Frob.Lists
