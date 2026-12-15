import Subthree.LoebConnected

/-! Isolate the contribution from the full block in the recursion. -/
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

lemma remove_full (a : A) (g : (A → Prop) → ℝ) :
    (∑ q ∈ choices a, g q) - (∑ q ∈ choices a, if q ≠ whole A then g q else 0) =
      g (whole A) := by
  rw [← sum_sub_distrib,sum_eq_single (whole A)]
  · simp
  · intro q _ hq
    rw [ite_eq_left hq,sub_self]
  · simp [choices,whole]

theorem Good.isolate (h : Good X Z hp Y H z) (s : A → J) (a : A) :
    rawMoment (kernel μ p Y z) H s -
      (∑ q ∈ choices a, if q ≠ whole A then connected (path μ hp) X Z z (subword s q) *
        rawMoment (kernel μ p Y z) H (remainder s q) else 0) =
      connected (path μ hp) X Z z s := by
  rw [h.expansion s a,remove_full,connected_full,empty_remainder,mul_one]

end Subthree.Frob.Loeb
