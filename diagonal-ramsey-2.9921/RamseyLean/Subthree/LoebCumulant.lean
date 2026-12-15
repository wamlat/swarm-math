import Subthree.LoebFullSet

/-! Joint cumulants defined solely by integration and the moment recursion on smaller blocks. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor.Rooted
variable {J Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) (H : J → Ω → ℝ)
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def rawMoment (s : A → J) := ∫ ω, monomial H s ω ∂ν

def whole (A : Type) : A → Prop := fun _ => True

def subword (s : A → J) (q : A → Prop) (a : Subtype q) := s a.val

def remainder (s : A → J) (q : A → Prop) := subword s (fun a => ¬q a)

omit [DecidableEq A] in
lemma card_block {q : A → Prop} (h : q ≠ whole A) :
    Fintype.card (Subtype q) < Fintype.card A := by
  have hn : ¬∀ a, q a := fun hh => h (funext fun a => propext (iff_true_intro (hh a)))
  obtain ⟨a,ha⟩ := not_forall.mp hn
  exact Fintype.card_subtype_lt ha

def cumulant {A : Type} [Fintype A] [DecidableEq A] (s : A → J) : ℝ :=
  if ha : Nonempty A then
    rawMoment ν H s - ∑ q ∈ choices (Classical.choice ha),
      if _h : q ≠ whole A then
        cumulant (subword s q) * rawMoment ν H (remainder s q)
      else 0
  else 0
termination_by Fintype.card A
decreasing_by exact card_block _h

end Subthree.Frob.Loeb
