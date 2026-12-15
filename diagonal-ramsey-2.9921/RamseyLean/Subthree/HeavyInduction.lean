import Subthree.HeavyStep

/-! For any varying pair restriction, heavy mass vanishing at order two propagates to every fixed larger order. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}

def heavyMass (R : Lists W L n) (P : ∀ i, L i → L i → Prop) (d i : ℕ) :=
  massOf (R.μ i) (R.f i) (large (R.μ i) (R.f i) (n i) d (P i))

theorem heavy_limit (hn : Tendsto n U atTop) (P : ∀ i, L i → L i → Prop)
    (h : Tendsto (R.heavyMass P 2) U (𝓝 0)) (hd : 2 ≤ d) :
    Tendsto (R.heavyMass P d) U (𝓝 0) := by
  induction d,hd using Nat.le_induction with
  | base => exact h
  | succ d hd ih =>
    have hl := ((lineCost_limit R.k d R.C).comp hn).add
      ((ih.mul_const (momentCap R.k (d+2) R.C)).sqrt.const_mul (↑(d+1):ℝ))
    rw [zero_mul,Real.sqrt_zero,mul_zero,add_zero] at hl
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    · exact Eventually.of_forall fun _ => massOf_pos _ _ _
    filter_upwards [R.valid,hn.eventually (eventual_room R.C d),
      hn.eventually (width_small R.k d)] with i hf hr ht
    exact hf.large_step hd hr ht (P i)

end Subthree.Frob.Lists
