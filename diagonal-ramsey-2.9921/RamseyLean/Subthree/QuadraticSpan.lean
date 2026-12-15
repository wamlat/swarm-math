import Subthree.QuadraticRestriction

/-! Use the algebra preserving the span of mixed products in both
orientations. This formulation includes adjoints and arbitrary words. -/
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

abbrev Raw (W I : ℕ → Type) := ∀ i, Mats W (IJ I) i
abbrev CoeffSeq (I : ℕ → Type) := ∀ i, Mats (IJ I) (IJ I) i

def products (μ : ∀ i, Weights (W i)) (I : ℕ → Type) [∀ i, Fintype (I i)] (n : ℕ → ℕ) :
    Set (Raw W I) :=
  {Z | ∃ x y : ∀ i, W i → Vec (I i), Family μ n x ∧ Family μ n y ∧ Z = matrix μ x y}

def mixed (μ : ∀ i, Weights (W i)) (I : ℕ → Type) [∀ i, Fintype (I i)] (n : ℕ → ℕ) :=
  Submodule.span ℝ (products μ I n)

lemma mixed_mem (hx : Family μ n x) (hy : Family μ n y) :
    matrix μ x y ∈ mixed μ I n := Submodule.subset_span ⟨x,y,hx,hy,rfl⟩

def act (R : CoeffSeq I) (Z : Raw W I) : Raw W I := fun i => Z i * R i

def Moves (μ : ∀ i, Weights (W i)) (n : ℕ → ℕ) (R : CoeffSeq I) :=
  ∀ Z ∈ mixed μ I n, act R Z ∈ mixed μ I n

lemma moves_of_products (R : CoeffSeq I)
    (h : ∀ x y : ∀ i, W i → Vec (I i), Family μ n x → Family μ n y →
      act R (matrix μ x y) ∈ mixed μ I n) : Moves μ n R := by
  intro Z hZ
  unfold mixed at hZ
  induction hZ using Submodule.span_induction with
  | mem Z hZ =>
    obtain ⟨x,y,hx,hy,rfl⟩ := hZ
    exact h x y hx hy
  | zero =>
    have he : act R (0 : Raw W I) = 0 := by ext; simp [act]
    rw [he]
    exact Submodule.zero_mem _
  | add F G _ _ hF hG =>
    have he : act R (F+G) = act R F + act R G := funext fun i => Matrix.add_mul _ _ _
    rw [he]
    exact Submodule.add_mem _ hF hG
  | smul r F _ hF =>
    have he : act R (r • F) = r • act R F := funext fun i => Matrix.smul_mul r (F i) (R i)
    rw [he]
    exact Submodule.smul_mem _ r hF

end Quad
end Subthree.Frob
