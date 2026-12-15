import Subthree.LoebFibreLimit

/-! Encode the two types of generators of the quadratic space in one finite array of signed terms. -/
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

structure SquareRecipe (μ : ∀ i, Weights (W i)) (I : ℕ → Type)
    [∀ i, Fintype (I i)] (N : ℕ → ℕ) where
  A : Type
  [fin : Fintype A]
  c : A → ℝ
  x : A → ∀ i, W i → Vec (I i)
  y : A → ∀ i, W i → Vec (I i)
  hx : ∀ a, Quad.Family μ N (x a)
  hy : ∀ a, Quad.Family μ N (y a)
  f : A → Mask W
  g : A → Mask W

attribute [instance] SquareRecipe.fin

def SquareRecipe.raw (D : SquareRecipe μ I N) : Quad.Kernels W :=
  fun i w v => ∑ a, D.c a * (⟪D.x a i w,D.y a i v⟫^2 + (D.f a).f i w * (D.g a).f i v)

lemma square_term (hn : Tendsto N U atTop) {K : Quad.Kernels W} (h : K ∈ Quad.tests μ I N) :
    ∃ (x y : ∀ i, W i → Vec (I i)) (f g : Mask W), Quad.Family μ N x ∧
      Quad.Family μ N y ∧ ∀ i w v, K i w v = ⟪x i w,y i v⟫^2 + f.f i w * g.f i v := by
  rcases h with ⟨x,y,hx,hy,rfl⟩|⟨f,g,rfl⟩
  · let z : Mask W := ⟨fun _ _ => 0,0,Eventually.of_forall fun _ _ => by simp⟩
    exact ⟨x,y,z,z,hx,hy,fun _ _ _ => by simp [z]⟩
  exact ⟨_,_,f,g,Quad.Family.zeros μ I hn,Quad.Family.zeros μ I hn,fun _ _ _ => by simp⟩

end Subthree.Frob.Loeb
