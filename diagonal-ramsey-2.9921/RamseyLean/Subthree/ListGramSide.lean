import Subthree.ListGramMoments

/-! A family of lists on one row law forms a side of the rectangular moment argument. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Tensor Tensor.Rooted
open scoped RealInnerProductSpace Matrix.Norms.Frobenius
variable {μ : ∀ i, Weights (W i)} {S : Lists W L n} {K J : Type}

def gramSide (R : K → Lists W L n) (hr : ∀ k, (R k).μ = μ) : Side μ L K where
  X i w k := (R k).rowVec i w
  moments k := by
    have h := (R k).row_moments
    rw [hr k] at h
    exact h

theorem gram_growth (R : K → Lists W L n) (hr : ∀ k, (R k).μ = μ) (k : K) :
    Growth μ (Tensor.component (gramSide R hr).X k) 2 := by
  have h := (R k).row_growth
  rw [hr k] at h
  exact h

lemma gram_single (R S : K → Lists W L n) (hr : ∀ k, (R k).μ = μ) (hs : ∀ k, (S k).μ = μ)
    (k : K) :
    Loeb.single (gramSide R hr) (gramSide S hs) k = paired ((R k).matchKernel (S k)) := by
  funext i w
  exact row_inner _ _ _ _ _

end Subthree.Frob.Lists
