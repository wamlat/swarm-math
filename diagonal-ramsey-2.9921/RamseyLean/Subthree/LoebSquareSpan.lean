import Subthree.LoebSquareRecipe

/-! Every approximating kernel in the span has an explicit finite representation with two masks per coefficient. -/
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

theorem square_span (hn : Tendsto N U atTop) {K : Quad.Kernels W}
    (h : K ∈ Submodule.span ℝ (Quad.tests μ I N)) : ∃ D : SquareRecipe μ I N, D.raw = K := by
  obtain ⟨S,hs,hK⟩ := Submodule.mem_span_finite_of_mem_span h
  obtain ⟨c,hc⟩ := Submodule.mem_span_iff_of_fintype.mp hK
  choose x y f g hx hy he using fun a : ↥S => square_term hn (hs a.property)
  let D : SquareRecipe μ I N := ⟨↥S,c,x,y,hx,hy,f,g⟩
  refine ⟨D,?_⟩
  rw [← hc]
  funext i w v
  simp only [SquareRecipe.raw,D,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun a _ => congrArg (c a * ·) (he a i w v).symm

variable (D : SquareRecipe μ I N)

def SquareRecipe.left : Side μ I D.A where
  X i w a := D.x a i w
  moments a := (D.hx a).moments

def SquareRecipe.right : Side μ I D.A where
  X i w a := D.y a i w
  moments a := (D.hy a).moments

def SquareRecipe.visible (p : ℕ → Level W) :=
  ∀ a, Sees p (D.f a).f ∧ Sees p (D.g a).f

end Subthree.Frob.Loeb
