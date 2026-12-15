import Subthree.CoefficientProcess

/-! Reduce the list estimate for any linear image to its individual two-block interactions. -/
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

variable {t : W → Table A I} {n : ℕ}

variable [Fintype I] [Fintype W] {μ : Weights W}

variable [Fintype J] {c : ℝ}

def splitCost (μ : Weights W) (t : W → Table A I) (S B : Finset A)
    (Z : Matrix J (Key S I) ℝ) (n : ℕ) :=
  (draws n μ).mean fun l => energy μ (fun w => Z*interaction t S B l w)

lemma RowCentered.increment (h : RowCentered μ t) (hs : S.Nonempty)
    (Z : Matrix J (Key S I) ℝ)
    (hh : ∀ B ∈ cuts S, splitCost μ t S B Z n ≤ c) :
    Increment μ (fun m l => Z*rows t S m l) (fun w => Z*oneRow t S w) n
      ((cuts S).card^2*c) := by
  apply Increment.of_sum (D := cuts S) (fun B l w => Z*interaction t S B l w)
  · intro l w
    rw [rows_cons hs,Matrix.mul_add,Matrix.mul_add,Matrix.mul_sum]
  · exact (h S hs).map Z
  · intro B hb w
    exact (weave_right (cut_sub hb) (oneRow t B w)
      (h.lists n _ (cut_left (cut_right hb)))).map Z
  · intro B hb l
    exact (weave_left (cut_sub hb) (h B (cut_left hb)) (rows t (S \ B) n l)).map Z
  · exact hh

end Slots

end Subthree.Frob
