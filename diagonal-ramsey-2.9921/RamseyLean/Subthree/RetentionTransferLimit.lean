import Subthree.RetentionFiniteWeights

/-! Uniform transfer at every fixed degree with arbitrary tests picked after the finite graph is known. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor Cells
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open _root_.Matrix
variable {I J K W V : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {ν : ∀ i, Weights (V i)}
  {p q i : ℕ} {n : ℕ → ℕ} {C b ε δ : ℝ}
  {x : ∀ i, W i → Vec (K i)} {Z : Event W → Seq (Cols K)} {L : ℕ → Level W}

theorem transfer_accurate (p q : ℕ) (ν : ∀ i, Weights (V i))
    (ha : Level.Accurate μ x L Z) (he : 0 < ε) (hb : 0 ≤ b) (hc : 0 ≤ C)
    (hn : Tendsto n U atTop) :
    ∀ᶠ l in atTop, ∀ᶠ i in U, ∀ (w : W i → ℝ)
      (u : (L l).Label → V i → Vec (I i)) (z : (L l).Label → V i → Vec (J i))
      (D : (L l).Label → Matrix (Shape (I i) (J i) p q) (K i) ℝ),
      (∀ v, |w v| ≤ 1) → (∀ a, Op (D a) (b * √((n i:ℝ)^(p+q)))) →
      (∀ a, pairMoment (ν i) (n i) (u a) p ≤ C^2) →
      (∀ a, pairMoment (ν i) (n i) (z a) q ≤ C^2) →
      transferLoss μ (L l) x Z i (ν i) w u z D ≤ ε := by
  have hp : 0 < b * √C + 1 := by positivity
  filter_upwards [accurate_mean ha (div_pos he hp)] with l hl
  filter_upwards [hl,hn.eventually (eventually_gt_atTop 0)] with i hi hn' w u z D hw hd hu hz
  have hn₁ : 0 < (n i:ℝ) := by exact_mod_cast hn'
  apply (transfer_bound (L l) (ν i) w u z D hn₁ hc hb hd hu hz (hi w hw)).trans
  rw [←mul_div_assoc,div_le_iff₀ hp]
  nlinarith only [he]

end Subthree.Frob.Residual.Retain
