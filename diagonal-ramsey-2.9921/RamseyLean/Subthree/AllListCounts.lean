import Subthree.RunKernel

/-! Every count with a common finite label type occurs as an original
generator product. Its number of slots may vary along the sequence. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}
open Overlaps Labels Observe
namespace Padded
variable {W V : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (J i)] {μ : ∀ i, Weights (W i)}

variable [∀ i, DecidableEq (I i)]

theorem all_counts (hr : Room J n) {R S : Lists W I n} (hu : R.μ = μ) (hv : S.μ = μ) :
    ∃ X ∈ family μ J n, ∃ Y ∈ family μ J n, image (X.pair Y) = image (R.counts S) := by
  have hs : ∀ᶠ i in U, ∃ X Y : Mats W J i,
      Form (μ i) X (n i) R.k R.C ∧ Form (μ i) Y (n i) S.k S.C ∧
      X*Yᵀ = R.matrix i * (S.matrix i)ᵀ := by
    filter_upwards [R.valid,S.valid,hr R.k] with i h₁ h₂ h₃
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (h₁.size.trans h₃)
    refine ⟨R.matrix i * slot e,S.matrix i * slot e,?_,?_,kernel e _ _⟩
    · rw [← hu]
      exact ⟨I i,_,e,R.f i,h₁,rfl⟩
    rw [← hv]
    exact ⟨I i,_,e,S.f i,h₂,rfl⟩
  obtain ⟨X,hX⟩ := witnesses hs
  obtain ⟨Y,hY⟩ := witnesses hX
  obtain ⟨A,ha,rfl⟩ := realize (hY.mono fun _ hi => hi.1)
  obtain ⟨B,hb,rfl⟩ := realize (hY.mono fun _ hi => hi.2.1)
  refine ⟨A,ha,B,hb,?_⟩
  rw [image_eq]
  apply tendsto_const_nhds.congr'
  filter_upwards [hY] with i hi
  exact (dist_eq_zero.mpr hi.2.2).symm

end Padded
end Subthree.Frob
