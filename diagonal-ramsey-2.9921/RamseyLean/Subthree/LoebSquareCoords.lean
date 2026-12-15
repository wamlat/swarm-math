import Subthree.LoebSquareError

/-! Use the exact centring constants in both projections of every finite quadratic pair. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {X : Ω → ℝ} {a b t x V : ℝ} {c : ℕ → ℝ}
variable [IsProbabilityMeasure ν] {F : ℕ → Ω → ℝ} {q : ℝ}

variable {Z Q : Bool → Ω → ℝ} (D : SquarePair ν Z)

def SquarePair.canonical : SquarePair ν Z :=
  { D with
    a := ∫ ω, squares D.H D.s ω ∂ν
    b := ∫ ω, squares D.H D.t ω ∂ν }

def SquarePair.coord : Bool → Ω → ℝ
  | true => centeredSquares ν (fun i => D.H (D.s i))
  | false => centeredSquares ν (fun i => D.H (D.t i))

def SquarePair.Axis : Bool → Type
  | true => D.A
  | false => D.B

instance SquarePair.finiteAxis (j : Bool) : Fintype (D.Axis j) := by
  cases j
  · exact D.fb
  · exact D.fa

theorem SquarePair.atoms (j : Bool) :
    Nonempty (FiniteAtoms ν (Z j + D.coord j) (D.Axis j)) := by
  cases j
  · exact D.marginals.2
  · exact D.marginals.1

lemma SquarePair.coord_lp (j : Bool) : MemLp (D.coord j) 2 ν := by
  have hz := D.family.lp (D.u j)
  rw [D.read] at hz
  simpa only [add_sub_cancel_left] using (Classical.choice (D.atoms j)).lp.sub hz

def QuadraticApprox (ν : Measure Ω) (Z Q : Bool → Ω → ℝ) : Prop :=
  ∃ D : ℕ → SquarePair ν Z, ∀ j,
    Tendsto (fun n => second ν ((D n).coord j - Q j)) atTop (𝓝 0)

end Subthree.Frob.Loeb
