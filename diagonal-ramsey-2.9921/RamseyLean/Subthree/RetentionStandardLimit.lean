import Subthree.RetentionDeviationAverage

/-! Uniform cell Gaussian prediction after the two spectral cutoffs. The finite coordinate choices may be made after fixing the graph. -/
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
open Localize (stacked stacked_kernel)
open Ent.Normal (pairVec pair_inner pair_norm)
variable {y : ∀ i, W i → Vec (I i)} {z : ∀ i, W i → Vec (J i)}
open Wick
variable {H : HasMoments μ (joined y z)} {A : Type} [Fintype A] [DecidableEq A]
variable [∀ i, DecidableEq (W i)] [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]
variable {hs : Separated μ y z} (P : Level W)

def Standard (A : Type) [Fintype A] [DecidableEq A] (μ : ∀ i, Weights (W i))
    (y : ∀ i, W i → Vec (I i)) (z : ∀ i, W i → Vec (J i))
    (n : ℕ → ℕ) (δ : ℝ) (L : ℕ → Level W) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, ∀ᶠ i in U,
    ∀ (R : Coordinates (finiteSplit μ (L l) i) (y i) (z i) (n i) δ)
      (w : (L l).Label → W i → ℝ), (∀ a v, |w a v| ≤ 1) →
        standardizedLoss (L l) A R w < ε

theorem standardized [Nonempty A]
    (ha : Level.Accurate μ (rowPower A (joined y z)) L (reference A H hs))
    (hy : ∀ᶠ i in U, ∀ w, ‖y i w‖^2 ≤ b*√(n i:ℝ))
    (hz : ∀ᶠ i in U, ∀ w, ‖z i w‖^2 ≤ C*(n i:ℝ)) (hd : 0 < δ) :
    Standard A μ y z n δ L := by
  intro ε he
  let c := 2*((1/√δ)^Fintype.card A)^2
  let d := 2*(gaussianSize A (√(b/δ+C/δ)))^2
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [ha (ε/2/c) (by positivity)] with l hl
  have hr := (rare_limit (L l) μ).const_mul d
  rw [mul_zero] at hr
  filter_upwards [hl,hy,hz,hr.eventually (gt_mem_nhds (half_pos he))] with
    i hg hu hv hi R w hw
  apply (standardized_bound (L l) H hs R hu hv hw).trans_lt
  have hb := mul_lt_mul_of_pos_left (hg w hw) hc
  rw [mul_div_cancel₀ _ hc.ne'] at hb
  exact (add_lt_add hb hi).trans_eq (add_halves _)

end Subthree.Frob.Residual.Retain
