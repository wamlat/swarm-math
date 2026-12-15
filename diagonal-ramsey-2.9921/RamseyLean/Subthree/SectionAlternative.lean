import Subthree.SectionFit

/-! Separate a failure of the large-section estimate from a fitted graph with small upper spectrum. -/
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

def SmallSections (μ : ∀ i, Weights (W i)) (x : ∀ i, W i → Vec (I i))
    (y : ∀ i, W i → Vec (J i)) (n : ℕ → ℕ) (D ξ : ℝ) :=
  ∀ M η : ℝ, 0 < M → 0 < η → ∀ᶠ i in U,
    ¬ Sections (μ i) (x i) (y i) (n i) D ξ M η

theorem section_alternative (S : Flat.Subspaces μ x n) (hn : Tendsto n U atTop)
    (hξ : 0 < ξ)
    (hx : ∀ᶠ i in U, ThirdInput (μ i) (x i) (y i) (n i) d b a C q B M ξ) :
    ∃ D, 1 ≤ D ∧ (HasFits μ x J n D ∨ SmallSections μ x y n D ξ) := by
  obtain ⟨D,hD⟩ := prices d b a C B M
  refine ⟨D,hD.unit,?_⟩
  apply or_iff_not_imp_left.mpr
  intro hh T η ht he
  rw [← Ultrafilter.frequently_iff_eventually,Filter.Frequently]
  simp only [not_not]
  exact fun ha => hh (fits_of_sections S hn hD hξ hx ht he ha)


end Localize

end Residual

end Subthree.Frob
