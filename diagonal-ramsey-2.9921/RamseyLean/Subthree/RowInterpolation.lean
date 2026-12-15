import Subthree.RowConstruction

/-! Uniform interpolation for corrected row models, with no hypotheses about lists. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

variable {A : Type} [DecidableEq A]
  {B C S U V : Finset A} {P Q R : Finset (Finset A)}
  {a b : ℝ} {f g β γ : Finset A → ℝ}

open Tensor Coupling Overlaps Observe

variable {I J K W V : Type} {x y : A → I}

variable [Fintype A] [Nonempty I]

variable [Fintype I] [Fintype K] {E : ∀ B : Finset A, Matrix (Key B I) K ℝ}
  {w : Finset A → ℝ} {D : Finset A} {i j : A}

variable {t : W → Table A I} {z : W → Vec K} {n : ℕ}

variable [Fintype J] [Fintype W] {μ : Weights W} {Z : Matrix J (A → I) ℝ}
  {c d H N L₀ : ℝ}

theorem interpolate_rows {δ : ℝ} (hδ : 0 < δ) (H C c : ℝ) (hi : i ∈ D) (hj : j ∉ D) :
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ N : ℝ, 2*L₀ ≤ N →
      ∀ {W I J K : Type} [Fintype W] [Fintype I] [Nonempty I] [Fintype J] [Fintype K]
        {μ : Weights W} {Z : Matrix J (A → I) ℝ} {t : W → Table A I}
        {x y : W → Vec J} {z : W → Vec K} {E : ∀ B : Finset A, Matrix (Key B I) K ℝ},
      Source μ x N c C → RowModel μ t Z D y z E N L₀ H → |rowSignal μ x y| < δ*N := by
  obtain ⟨L₀,hl,hu⟩ := uniform_interpolation hδ (constructionPrice D i H) C c (Fintype.card A)
  refine ⟨L₀,hl,fun N hn => ?_⟩
  obtain ⟨n,hs,_,_,he⟩ := hu N hn
  intro W I J K _ _ _ _ _ μ Z t x y z E hx h
  exact he hx (h.construct hi hj (by linarith) (by linarith) hs)

end Slots

end Subthree.Frob
