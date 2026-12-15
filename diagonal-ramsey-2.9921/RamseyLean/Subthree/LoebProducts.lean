import Subthree.LoebCoordinates

/-! Every finite product is represented on the joint outcome, including products with repeated coordinates. -/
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

def monomial (H : J → Ω → ℝ) (s : A → J) (ω : Ω) := ∏ a, H (s a) ω

omit [DecidableEq A] [StandardBorelSpace Ω] [Nonempty Ω] in
lemma Reads.monomial_meas (h : Reads X Z Y H) (s : A → J) : Measurable (monomial H s) :=
  Finset.measurable_prod _ fun i _ => (h.2 (s i)).1

omit [DecidableEq A] [StandardBorelSpace Ω] [Nonempty Ω] in
theorem Reads.product (h : Reads X Z Y H) (s : A → J) :
    Converges (draws μ) (entries (X.take s) (Z.take s)) (fun x => monomial H s (Y x)) := by
  filter_upwards [ae_all_iff.mpr fun a => (h.2 (s a)).2] with x hx
  exact tendsto_finsetProd univ (fun i _ => hx i)

def test (X Z : Side μ I J) (s : A → J) (a : A) : TestArray μ where
  I := I
  A := A
  X := X.take s
  Y := Z.take s
  a := a

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem Reads.represents (h : Reads X Z Y H) (s : A → J) (a : A) :
    Represents (test X Z s a) Y (monomial H s) :=
  Loeb.represents _ (h.monomial_meas s) (h.product s)

end Subthree.Frob.Loeb
