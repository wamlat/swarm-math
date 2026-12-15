import Subthree.BiasBlocks

/-! Collect both Gaussian coordinates and both finite square tests into one finite vector. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N Z X Y : Ω → ℝ}
  {r n m : ℕ} {v t u : ℝ}
variable {C : ℕ → ℕ → ℝ}
variable {A B J K : Type} [Fintype A] [Fintype B]
open Poisson
variable {H : J → Ω → ℝ} {D : K → Ω → ℕ} {s : A → J}
  {S : Finset K} {c : ↥S → ℝ} {d : A → ℝ}
open Compare
variable {G Q : Bool → Ω → ℝ} {U : Bool → SquareBlock J}

abbrev Slots (U : Bool → SquareBlock J) := Bool ⊕ (Σ j, (U j).A)

def select (U : Bool → SquareBlock J) : Slots U → Bool ⊕ J :=
  Sum.elim Sum.inl (fun v => .inr ((U v.1).s v.2))

def decodeSum (U : Bool → SquareBlock J) (x : Slots U → ℝ) (j : Bool) :=
  x (.inl j) + ((∑ i, (U j).c i * x (.inr ⟨j,i⟩) ^ 2) - (U j).b)

def readSum (U : Bool → SquareBlock J) (x : Slots U → ℝ) : Plane :=
  (decodeSum U x true, decodeSum U x false)

lemma read_meas (U : Bool → SquareBlock J) : Measurable (readSum U) := by
  unfold readSum decodeSum
  fun_prop

def approx (G : Bool → Ω → ℝ) (H : J → Ω → ℝ) (U : Bool → SquareBlock J) (j : Bool) :=
  G j + (U j).estimate H

omit [MeasurableSpace Ω] in
lemma read_approx (G : Bool → Ω → ℝ) (H : J → Ω → ℝ) (U : Bool → SquareBlock J) :
    readSum U ∘ block (Sum.elim G H) (select U) = coords (approx G H U) := rfl

lemma Separate.squares (h : Separate ν D (Sum.elim G H)) (U : Bool → SquareBlock J) :
    IndepFun (coords (approx G H U)) (state D) ν := by
  rw [← read_approx]
  exact h.comp (select U) (read_meas U)

end Subthree.Frob.Loeb.Bias
