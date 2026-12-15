import Subthree.LoebJoinReads

/-! Two diffuse families with square-root growth are jointly Gaussian after simultaneous preparation. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor Tensor.Rooted
variable {p : ℕ → Level W} {P : Level W} {n m : ℕ}
open scoped RealInnerProductSpace Matrix.Norms.Frobenius
variable [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {I : ℕ → Type} [∀ i, Fintype (I i)] {N : ℕ → ℕ}
open Ent.Normal (pairVec pair_inner)
variable {L : ℕ → Type} [∀ i, Fintype (L i)] {J K : Type}
  {X Z : Side μ I J} {X' Z' : Side μ L K} {b : ℝ}
variable [∀ i, Nonempty (W i)] {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  {Y : Point (Pair W) → Ω} {H : J → Ω → ℝ} {H' : K → Ω → ℝ}

theorem Prepared.joined [Countable J] [Countable K] (hp : Monotone p)
    (ht : Prepared (joinSide X X') (joinSide Z Z') p)
    (h : Reads X Z Y H) (h' : Reads X' Z' Y H')
    (hd : ∀ j, Diffuse μ (component X.X j)) (hd' : ∀ j, Diffuse μ (component X'.X j))
    (hg : ∀ j, Growth μ (component X.X j) 1) (hg' : ∀ j, Growth μ (component X'.X j) 1) :
    ∀ᵐ z ∂typesLaw μ p, Family (kernel μ p Y z) (Sum.elim H H') := by
  have he := h.join h'
  have h1 := ae_all_iff.mpr fun j => h.mean_zero hp j (hd j)
  have h2 := ae_all_iff.mpr fun k => h'.mean_zero hp k (hd' k)
  have hb := join_growth hg hg'
  filter_upwards [ht.good hp he,h1,h2] with z hz hx hy
  refine GaussianMoments.family (H := Sum.elim H H') ⟨hz.law,?_,?_⟩ fun k => (he.2 k).1
  · rintro (j|k)
    · exact (hx j).2
    exact (hy k).2
  intro A _ _ s hs
  apply hz.three s (G := univ) (by simpa using hs)
  intro a
  simp only [mem_univ,ite_true]
  exact hb _

end Subthree.Frob.Loeb
