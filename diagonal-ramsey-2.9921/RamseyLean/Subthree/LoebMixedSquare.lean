import Subthree.LoebRectZero

/-! Second moment bound for the product of two entries from different arrays. -/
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
  {Y : Point (Pair W) → Ω} {f g : Ω → ℝ}
open scoped RealInnerProductSpace
variable {I : ℕ → Type} [∀ i, Fintype (I i)] {J K : Type}
  {X Z : Side μ I J} {X' Z' : Side μ I K} {H : J → Ω → ℝ} {H' : K → Ω → ℝ}

def combine (X : Side μ I J) (X' : Side μ I K) (j : J) (k : K) : Side μ I Bool where
  X i w b := if b then X.X i w j else X'.X i w k
  moments b := by
    cases b
    · exact X'.moments k
    · exact X.moments j

omit [∀ i, Nonempty (W i)] in
lemma mixed_square (X Z : Side μ I J) (X' Z' : Side μ I K) (j : J) (k : K) :
    Square (draws μ) (fun i w => single X Z j i w * single X' Z' k i w) := by
  have he : entries (combine X X' j k) (combine Z Z' j k) =
      fun i w => single X Z j i w * single X' Z' k i w := by
    funext i w
    rw [entries,Side.entry,Fintype.prod_bool]
    rfl
  rw [← he]
  exact entries_square _ _

omit [StandardBorelSpace Ω] [Nonempty Ω] in
lemma Reads.mixed (h : Reads X Z Y H) (h' : Reads X' Z' Y H') (j : J) (k : K) :
    Converges (draws μ) (fun i w => single X Z j i w * single X' Z' k i w)
      (fun x => H j (Y x) * H' k (Y x)) := by
  filter_upwards [(h.2 j).2,(h'.2 k).2] with x hu hv
  exact hu.mul hv

end Subthree.Frob.Loeb
