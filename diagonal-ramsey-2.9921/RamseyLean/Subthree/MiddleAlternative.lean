import Subthree.MiddleRange

/-! Choose the regression constants once, before choosing either endpoint of the middle interval. -/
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

variable [∀ i, DecidableEq (W i)] {H κ : ℝ}

def HasMiddle (μ : ∀ i, Weights (W i)) (x : ∀ i, W i → Vec (I i))
    (J : ℕ → Type) [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (n : ℕ → ℕ) (D : ℝ) :=
  ∃ r B ε H K₁ ξ : ℝ, 0 < r ∧ 0 < B ∧ 0 < ε ∧ 0 < H ∧ 0 < K₁ ∧ 0 < ξ ∧
    ∀ κ δ : ℝ, 0 < κ → 0 < δ → ∀ᶠ i in U,
      ∃ f : Fitted (μ i) (x i) (J i) (n i) r D B ε H K₁ ξ, f.Middle κ δ

theorem HasFits.middle (h : HasFits μ x J n D) (hd : 0 < D) (hn : Tendsto n U atTop)
    (hx : ∀ᶠ i in U, Prior (μ i) (x i) (n i) d b a C) (hp : PolarTests μ x n) :
    HasMiddle μ x J n D := by
  obtain ⟨r,B,ε,hr,hb,he,hf⟩ := h
  let H := 1/√(smallLevel D ε)
  let ξ := ε/(4*D)
  have hh : 0 < H := one_div_pos.mpr (Real.sqrt_pos.mpr (smallLevel_pos hd he))
  have hξ : 0 < ξ := div_pos he (by positivity)
  have ht : 0 < ξ/4 := by positivity
  refine ⟨r,B,ε,H,fitLevel D ε,ξ,hr,hb,he,hh,fitLevel_pos hd he,hξ,?_⟩
  intro κ δ hk hδ
  filter_upwards [hf δ (ξ/4) hδ ht,
    lower_uniform hn hx hp hr hd hb hh hk ht J ε (fitLevel D ε) ξ] with i hu hl
  obtain ⟨f,hu⟩ := hu
  exact ⟨f,middle_range f hu (hl f)⟩


end Localize

end Residual

end Subthree.Frob
