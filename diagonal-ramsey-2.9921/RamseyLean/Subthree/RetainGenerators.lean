import Subthree.RetainSign

/-! Each selected linear combination of square tests remains valid with all its moment bounds on a countably generated filter. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Quad
open Overlaps Tensor

variable {V W : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {x y : ∀ i, W i → Vec (I i)}

def familyAt (μ : ∀ i, Weights (W i)) (n : ℕ → ℕ) (L : Filter ℕ)
    (x : ∀ i, W i → Vec (I i)) :=
  ∃ (k : ℕ) (C : ℝ), ∀ᶠ i in L, SG (μ i) (x i) (n i) k C

def testsAt (μ : ∀ i, Weights (W i)) (I : ℕ → Type) [∀ i, Fintype (I i)]
    (n : ℕ → ℕ) (L : Filter ℕ) : Set (Kernels W) :=
  {K | (∃ x y : ∀ i, W i → Vec (I i), familyAt μ n L x ∧ familyAt μ n L y ∧
          K = fun i w v => ⟪x i w,y i v⟫^2) ∨
       (∃ (f g : Mask W) (M N : ℝ), (∀ᶠ i in L, ∀ w, |f.f i w| ≤ M) ∧
          (∀ᶠ i in L, ∀ w, |g.f i w| ≤ N) ∧ K = fun i w v => f.f i w * g.f i v)}

lemma Family.keep (h : Family μ n x) : Retain (fun L => familyAt μ n L x) := by
  obtain ⟨k,C,h⟩ := h
  exact (Retain.event h).mono fun _ hu => ⟨k,C,hu⟩

lemma keep_combination {K : Kernels W} (h : K ∈ Submodule.span ℝ (tests μ I n)) :
    Retain fun L => K ∈ Submodule.span ℝ (testsAt μ I n L) := by
  refine Retain.span (T := tests μ I n) ?_ h
  rintro K (⟨x,y,hx,hy,rfl⟩|⟨f,g,rfl⟩)
  · exact (hx.keep.and hy.keep).mono fun _ hu => Or.inl ⟨x,y,hu.1,hu.2,rfl⟩
  obtain ⟨M,hM⟩ := f.bound
  obtain ⟨N,hN⟩ := g.bound
  exact ((Retain.event hM).and (Retain.event hN)).mono fun _ hu =>
    Or.inr ⟨f,g,M,N,hu.1,hu.2,rfl⟩

end Quad
end Subthree.Frob
