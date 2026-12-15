import Subthree.RunPrefixIndependence

/-! The proper-block recursion for cumulants can be rooted at any slot of a family satisfying the moment identities. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N Z X Y : Ω → ℝ}
  {r n m : ℕ} {v t u : ℝ}
variable {C : ℕ → ℕ → ℝ}
variable {A B J K : Type} [Fintype A] [Fintype B]
open Tensor.Rooted
variable {H : J → Ω → ℝ} [DecidableEq A] [DecidableEq B]

def proper (ν : Measure Ω) (H : J → Ω → ℝ) (s : A → J) (q : A → Prop) :=
  if q ≠ whole A then cumulant ν H (subword s q) * rawMoment ν H (remainder s q) else 0

lemma strip_eq (h : MomentLaw ν H) (s : A → J) (a : A) :
    rawMoment ν H s - (∑ q ∈ choices a, proper ν H s q) =
      cumulant ν H (subword s (whole A)) * rawMoment ν H (remainder s (whole A)) := by
  unfold proper
  rw [h.expand s a,remove_full]

lemma proper_root (h : MomentLaw ν H) (s : A → J) (a : A) :
    cumulant ν H s = rawMoment ν H s - ∑ q ∈ choices a, proper ν H s q := by
  have ha : Nonempty A := ⟨a⟩
  rw [strip_eq h s a,← strip_eq h s (Classical.choice ha)]
  rw [cumulant,dite_eq_left ha]
  congr 1

end Subthree.Frob.Loeb.Bias
