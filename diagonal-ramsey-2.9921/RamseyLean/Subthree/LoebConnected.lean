import Subthree.LoebCumulant

/-! The conditional mixed moment is a sum over the block containing a chosen slot. -/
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

def connected (D : Trajectory μ p (typesLaw μ p)) (X Z : Side μ I J)
    (z : Types p) (s : A → J) :=
  D.atLimit (cumulantCell (X.take s) (Z.take s)) z

theorem Good.expansion (h : Good X Z hp Y H z) (s : A → J) (a : A) :
    rawMoment (kernel μ p Y z) H s =
      ∑ q ∈ choices a, connected (path μ hp) X Z z (subword s q) *
        rawMoment (kernel μ p Y z) H (remainder s q) := by
  rw [rawMoment,(h.moment s).2]
  refine (h.valid.recursion s a).2.2.trans ?_
  apply sum_congr rfl
  intro q _
  rw [rawMoment,(h.moment _).2]
  rfl

lemma connected_full (s : A → J) (hp : Monotone p) (z : Types p) :
    connected (path μ hp) X Z z (subword s (whole A)) = connected (path μ hp) X Z z s := by
  unfold connected
  rw [cumulant_rename X Z (e := (Equiv.subtypeUnivEquiv (p := whole A) (fun _ => trivial)).symm)
    (s := s) (t := subword s (whole A)) (fun _ => rfl)]

omit [DecidableEq A] in
lemma empty_remainder (s : A → J) (z : Types p) (Y : Point (Pair W) → Ω) (H : J → Ω → ℝ) :
    rawMoment (kernel μ p Y z) H (remainder s (whole A)) = 1 := by
  let _ : IsEmpty {a : A // ¬ whole A a} := ⟨fun a => a.property trivial⟩
  simp [rawMoment,monomial]

end Subthree.Frob.Loeb
