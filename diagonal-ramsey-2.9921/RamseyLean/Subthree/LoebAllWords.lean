import Subthree.LoebProducts

/-! Choose the row labels once for all finite words in a countable family of Gram entries. -/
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

abbrev Word (J : Type) := Σ n : ℕ, (Fin n → J) × Fin n

def plan (X Z : Side μ I J) (w : Word J) := test X Z w.2.1 w.2.2

def Prepared (X Z : Side μ I J) (p : ℕ → Level W) : Prop :=
  ∀ w, (plan X Z w).ready p

omit [∀ i, Nonempty (W i)] in
theorem prepare [Countable J] (X Z : Side μ I J) (q : κ → Level W) :
    ∃ p : ℕ → Level W, Monotone p ∧ (∀ k, ∀ᶠ n in atTop, q k ≤ p n) ∧
      ∀ s : ℕ → Level W, (∀ᶠ n in atTop, p n ≤ s n) → Prepared X Z s :=
  universal_sequence (plan X Z) q

def Valid (X Z : Side μ I J) (hp : Monotone p) (Y : Point (Pair W) → Ω)
    (H : J → Ω → ℝ) (z : Types p) : Prop :=
  ∀ (n : ℕ) (s : Fin n → J) (a : Fin n),
    Integrable (monomial H s) (kernel μ p Y z) ∧
    (∫ ω, monomial H s ω ∂kernel μ p Y z) =
      (path μ hp).atLimit (momentCell (X.take s) (Z.take s)) z ∧
    Identity (path μ hp) (X.take s) (Z.take s) a z

theorem Prepared.valid (hp : Monotone p) (ht : Prepared X Z p) (h : Reads X Z Y H)
    [Countable J] : ∀ᵐ z ∂typesLaw μ p, Valid X Z hp Y H z := by
  have hl := simultaneous (plan X Z) hp ht h.1 (fun w => monomial H w.2.1)
    (fun w => h.represents _ _)
  exact hl.mono fun z hz n s a => hz ⟨n,s,a⟩

end Subthree.Frob.Loeb
