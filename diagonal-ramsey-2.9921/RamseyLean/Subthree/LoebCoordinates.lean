import Subthree.LoebMoments

/-! A coordinate for each single Gram entry, using the same pair of rows throughout. -/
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
  (X Z : Side μ I J) [Fintype A] [DecidableEq A]

def single (j : J) (i : ℕ) (w : Pair W i) : ℝ := ⟪X.X i w.1 j,Z.X i w.2 j⟫

omit [∀ i, Nonempty (W i)] in
lemma single_square (j : J) : Square (draws μ) (single X Z j) := by
  have he : single X Z j = entries (X.take fun _ : Unit => j) (Z.take fun _ : Unit => j) := by
    funext i w
    simp [single,entries,Side.entry,Side.take]
  rw [he]
  exact entries_square _ _

def coordinates (x : Point (Pair W)) (j : J) := value (single X Z j) x

theorem coordinates_meas [Countable J] : AEMeasurable (coordinates X Z) (pairLaw μ) :=
  AEMeasurable.of_eval fun j => (single_square X Z j).converges.meas.aemeasurable

def Reads (Y : Point (Pair W) → Ω) (H : J → Ω → ℝ) : Prop :=
  AEMeasurable Y (pairLaw μ) ∧ ∀ j, Measurable (H j) ∧
    Converges (draws μ) (single X Z j) (fun x => H j (Y x))

theorem reads_coordinates [Countable J] :
    Reads X Z (coordinates X Z) (fun j ω => ω j) :=
  ⟨coordinates_meas _ _,fun j => ⟨measurable_pi_apply j,(single_square _ _ _).converges⟩⟩

end Subthree.Frob.Loeb
