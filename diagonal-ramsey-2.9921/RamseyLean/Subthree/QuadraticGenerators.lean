import Subthree.QuadraticSupport

/-! The family of square generators. Their raw matrices are fixed
on every index, while their estimates need only hold eventually. -/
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

abbrev IJ (I : ℕ → Type) (i : ℕ) := I i × I i

def matrix (μ : ∀ i, Weights (W i)) (x y : ∀ i, W i → Vec (I i)) (i : ℕ) :=
  features (μ i) (x i) (y i)

def family (μ : ∀ i, Weights (W i)) (I : ℕ → Type) [∀ i, Fintype (I i)] (n : ℕ → ℕ) :
    Set (Generator W (IJ I) n) :=
  {A | ∃ x : ∀ i, W i → Vec (I i), Family μ n x ∧ A.T = matrix μ x x}

lemma Family.realize (hx : Family μ n x) :
    ∃ A ∈ family μ I n, A.T = matrix μ x x := by
  obtain ⟨k,C,h⟩ := hx
  have hc := zero_le_one.trans h.exists.choose_spec.one
  let b := C + C^2 * 2
  have hs : ∀ᶠ i in U, ‖matrix μ x x i‖ ≤ b * √(n i:ℝ) :=
    h.mono fun _ hi => hi.second.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (Real.sqrt_nonneg _))
  have hf : ∀ᶠ i in U, ‖gram (matrix μ x x) i‖ ≤ b :=
    h.mono fun _ hi => hi.fourth.trans (le_add_of_nonneg_left hc)
  exact ⟨⟨matrix μ x x,b,by unfold b; positivity,hs,hf⟩,
    ⟨x,⟨k,C,h⟩,rfl⟩,rfl⟩

lemma supported [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (W i)]
    (hn : Tendsto n U atTop) {A : Generator W (IJ I) n} (ha : A ∈ family μ I n) :
    Nonempty (Support A) := by
  obtain ⟨x,⟨k,C,h⟩,he⟩ := ha
  obtain ⟨P,hP⟩ := witnesses (h.mono fun _ hi => hi.supported)
  exact ⟨hn,(k:ℝ),P,by rw [he]; exact hP⟩

end Quad
end Subthree.Frob
