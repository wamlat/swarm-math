import Subthree.ListCoefficients

/-! Centering the coefficients of one row centers every list and both sides of each interaction. -/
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

def RowCentered (μ : Weights W) (t : W → Table A I) :=
  ∀ S, S.Nonempty → Centered μ (oneRow t S)

namespace RowCentered

variable (h : RowCentered μ t)
include h

lemma step_of (hs : S.Nonempty)
    (hc : ∀ B, B.Nonempty → Centered (draws n μ) (rows t B n)) :
    Coupling.Step μ (rows t S n) (oneRow t S) (rows t S (n+1))
      (fun l w => ∑ B ∈ cuts S, interaction t S B l w) := by
  refine ⟨rows_cons hs t,h S hs,?_,?_⟩
  · intro w
    apply Centered.sum (X := fun B l => interaction t S B l w)
    intro B hb
    exact weave_right (cut_sub hb) (oneRow t B w) (hc _ (cut_left (cut_right hb)))
  · intro l
    apply Centered.sum (X := fun B => interaction t S B l)
    intro B hb
    exact weave_left (cut_sub hb) (h B (cut_left hb)) (rows t (S \ B) n l)

lemma lists (n : ℕ) : ∀ S, S.Nonempty → Centered (draws n μ) (rows t S n) := by
  induction n with
  | zero =>
    intro S hs
    simp [Centered,meanVec,rows_start hs]
  | succ n ih =>
    intro S hs
    exact (h.step_of hs ih).centered (ih S hs)

lemma process (hs : S.Nonempty) : Process μ (rows t S) (oneRow t S) :=
  ⟨rows_start hs t,fun n => ⟨_,h.step_of hs (h.lists n)⟩⟩

end RowCentered

end Slots

end Subthree.Frob
