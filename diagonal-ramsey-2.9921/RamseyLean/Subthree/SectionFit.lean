import Subthree.UniformFit

/-! Given large sections on the fixed band, all fits can use the same constants before setting the upper threshold. -/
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

def HasFits (μ : ∀ i, Weights (W i)) (x : ∀ i, W i → Vec (I i))
    (J : ℕ → Type) [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (n : ℕ → ℕ) (D : ℝ) :=
  ∃ r B ε : ℝ, 0 < r ∧ 0 < B ∧ 0 < ε ∧
    ∀ δ τ : ℝ, 0 < δ → 0 < τ → ∀ᶠ i in U, Fitting (μ i) (x i) (J i) (n i) r D B ε δ τ

theorem fits_of_sections {T : ℝ}
    (S : Flat.Subspaces μ x n) (hn : Tendsto n U atTop)
    (hc : Prices d b a C B M D) (hξ : 0 < ξ)
    (hx : ∀ᶠ i in U, ThirdInput (μ i) (x i) (y i) (n i) d b a C q B M ξ)
    (hm : 0 < T) (hη : 0 < η)
    (ha : ∀ᶠ i in U, Sections (μ i) (x i) (y i) (n i) D ξ T η) :
    HasFits μ x J n D := by
  have hd := zero_lt_one.trans_le hc.unit
  have hk := cut_level_pos hd (tolerance_pos hd hξ)
  obtain ⟨C',ε,hc',he,hp⟩ := schedule hd hk hm hη (D^2)
  let r := fraction (reserve D ξ) C'
  have hr : 0 < r := fraction_pos (reserve_pos hd hξ) hc'
  let B' := height r C' D ε ^ 2
  have hb : 0 < B' := sq_pos_of_pos (height_pos hr hd he C')
  have hl : 0 < r/4*ε := by positivity
  refine ⟨r,B',r/4*ε,hr,hb,hl,?_⟩
  intro δ τ hδ ht
  filter_upwards [hx,ha,flat_ready S hn hd hξ hr hδ ht B' b] with i hi hu hi'
  obtain ⟨hf,hl₁,hl₂,h₄⟩ := hi'
  obtain ⟨h₁,h₂⟩ := bounds_of_input hi hc
  obtain ⟨L₁,e,hL,hr₁⟩ := detection_of_sections h₁ h₂ hξ hi.signal hm hη hu
    hc' he hp hf hl₁ rfl hl₂
  exact fit_available hr₁ hr hl hb hδ ht hi.prior hf (S.pos i) hL h₄


end Localize

end Residual

end Subthree.Frob
