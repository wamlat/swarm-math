import Subthree.LoebBoxIntersection

/-! A finite family of exponential sum inequalities implies the full Gaussian comparison for quadratic sublevel events. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J K : Type} {H : J → Ω → ℝ} {G : K → Ω → ℝ}
variable {a b x y t : ℝ} {m n : ℕ}
variable [Fintype J] [Fintype K] {P : J → ExpSum} {R : K → ExpSum}

def ExpCorrelation :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {A B : Type} [Fintype A] [Fintype B] {X : A → Ω → ℝ} {Y : B → Ω → ℝ},
    Family ν (Sum.elim X Y) → ∀ (P : A → ExpSum) (R : B → ExpSum),
      (∀ i, (P i).Good) → (∀ j, (R j).Good) →
      (∫ ω, boxTest P X ω ∂ν) * (∫ ω, boxTest R Y ω ∂ν) ≤
        ∫ ω, boxTest P X ω * boxTest R Y ω ∂ν

theorem ExpCorrelation.boxes (h : ExpCorrelation) : BoxCorrelation := by
  intro Ω _ ν _ A B _ _ X Y hh a b
  have hx : ∀ i, Measurable (X i) := fun i => hh.meas (.inl i)
  have hy : ∀ j, Measurable (Y j) := fun j => hh.meas (.inr j)
  have hl := (cutoff_integral (ν := ν) hx a).mul (cutoff_integral (ν := ν) hy b)
  have hr := cutoff_inter (ν := ν) hx hy a b
  have ht := le_of_tendsto_of_tendsto' hl hr fun n =>
    h hh (cuts a n) (cuts b n) (fun i => cutoff_good (a i) n) (fun j => cutoff_good (b j) n)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_mul]
  exact ht

theorem ExpCorrelation.squares (h : ExpCorrelation) : SquareCorrelation := BoxCorrelation.squares h.boxes

end Subthree.Frob.Loeb
