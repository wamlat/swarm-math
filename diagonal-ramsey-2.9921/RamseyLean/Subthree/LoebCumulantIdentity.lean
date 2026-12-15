import Subthree.LoebProper

/-! The primitive projection is the joint cumulant of the actual conditional law. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor.Rooted
variable {p : ℕ → Level W} {n m : ℕ}
open ProbabilityTheory
variable [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] {μ : ∀ i, Weights (W i)}
  {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  {Y : Point (Pair W) → Ω} {f : Ω → ℝ}
open scoped RealInnerProductSpace
variable {ι κ : Type} [Countable ι] [Countable κ]
variable {I : ℕ → Type} [∀ i, Fintype (I i)] {J : Type}
  {X Z : Side μ I J} [Fintype A] [DecidableEq A]
variable {H : J → Ω → ℝ}
variable {hp : Monotone p} {z : Types p}

theorem Good.cumulant_eq (h : Good X Z hp Y H z)
    {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (s : A → J) :
    cumulant (kernel μ p Y z) H s = connected (path μ hp) X Z z s := by
  rw [cumulant,dite_eq_left (inferInstance : Nonempty A)]
  refine Eq.trans ?_ (h.isolate s (Classical.choice (inferInstance : Nonempty A)))
  congr 1
  apply sum_congr rfl
  intro q hq
  have hqa := (mem_filter.mp hq).2
  let _ : Nonempty (Subtype q) := ⟨⟨_,hqa⟩⟩
  by_cases hne : q ≠ whole A
  · rw [dite_eq_left hne,ite_eq_left hne,h.cumulant_eq (subword s q)]
  · rw [dite_eq_right hne,ite_eq_right hne]
termination_by Fintype.card A
decreasing_by exact card_block hne

end Subthree.Frob.Loeb
