import Subthree.LowerSpectrum

/-! The low spectral estimate holds for every fit once the prior and polar bounds hold along a sequence. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Localize
variable {W : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (I i)]
  [∀ i, DecidableEq (J i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}

  {y : ∀ i, W i → Vec (J i)} {r D B M d b a C q ξ ε η δ τ K₁ : ℝ}

def PolarTests (μ : ∀ i, Weights (W i)) (x : ∀ i, W i → Vec (I i)) (n : ℕ → ℕ) :=
  ∀ C B D η : ℝ, 0 ≤ C → 0 ≤ B → 0 ≤ D → 0 < η → ∀ q : ℝ,
    ∀ᶠ i in U, Polar (μ i) (x i) (n i) C B q D η

variable [∀ i, DecidableEq (W i)] {H κ : ℝ}

theorem lower_uniform (hn : Tendsto n U atTop) (hx : ∀ᶠ i in U, Prior (μ i) (x i) (n i) d b a C)
    (hp : PolarTests μ x n)
    (hr : 0 < r) (hd : 0 < D) (hb : 0 < B) (hh : 0 < H) (hk : 0 < κ) (ht : 0 < τ)
    (J : ℕ → Type) [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] (ε K₁ ξ : ℝ) :
    ∀ᶠ i in U, ∀ f : Fitted (μ i) (x i) (J i) (n i) r D B ε H K₁ ξ, f.Lower κ τ := by
  obtain ⟨j,hj⟩ := hx.exists
  have ha := hj.rate
  have hc : 0 < C := by
    apply zero_lt_one.trans_le
    rw [← (μ j).avg_const 1]
    exact ((μ j).avg_mono fun _ _ => Real.one_le_exp (by positivity)).trans hj.overlap
  obtain ⟨M,η,u,N₀,hs⟩ := low_schedule hh hb ha hk (div_pos ht hr) C
  have hlim : Tendsto (fun i => (n i:ℝ)) U atTop := tendsto_natCast_atTop_atTop.comp hn
  filter_upwards [hx,hlim.eventually (eventually_ge_atTop N₀),
    hp (2*B) _ _ _ (by positivity) (noiseMoments_nn hs.infoPos B) hd.le hs.testPos B]
    with i hi hu hf f
  exact lower_spectrum f hs hi hc hu hb hk hr ht hf


end Localize

end Residual

end Subthree.Frob
