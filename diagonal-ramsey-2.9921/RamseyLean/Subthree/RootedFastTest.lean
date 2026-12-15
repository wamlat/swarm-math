import Subthree.RootedTrajectoryError

/-! Requirements for one labelled mixed moment and the terms in its recursion. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable {K : ℕ → Type} [∀ i, Fintype (K i)] {W : ℕ → Type} [∀ i, Fintype (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
open Cells
variable {P Q L : Level W} {t : Q.Label → P.Label} {a b c d M N ε : ℝ}
variable {H F G : Table W}
open MeasureTheory
open scoped ENNReal
variable {Z : Type} [MeasurableSpace Z] {ρ : Measure Z}
  {F₁ F₂ : ℕ → Z → ℝ} {p : ℕ → Level W}
variable (D : Trajectory μ p ρ)
variable (X Y : Side μ I A)

structure Ready (X Y : Side μ I A) (a : A) (p : ℕ → Level W) : Prop where
  error : Summable fun n => magnitude μ (remainderTable X Y a) (p n)
  full : FastTable μ p (momentCell X Y)
  core : FastTable μ p (cumulantCell X Y)
  first : ∀ q, FastTable μ p
    (cumulantCell (X.left (Equiv.sumCompl q)) (Y.left (Equiv.sumCompl q)))
  rest : ∀ q, FastTable μ p
    (momentCell (X.right (Equiv.sumCompl q)) (Y.right (Equiv.sumCompl q)))

def speed (μ : ∀ i, Weights (W i)) (H : Table W) (P : Level W) :=
  √(gapToSup μ H P)

lemma RegularTable.speed_zero (h : RegularTable μ H) :
    Tendsto (speed μ H) atTop (𝓝 0) := by
  simpa only [Real.sqrt_zero] using! h.small.sqrt

abbrev Request (A : Type) := Option (Bool × Option (A → Prop))

def requirement (a : A) : Request A → Level W → ℝ
  | none => magnitude μ (remainderTable X Y a)
  | some (false,none) => speed μ (momentCell X Y)
  | some (true,none) => speed μ (cumulantCell X Y)
  | some (true,some q) => speed μ
      (cumulantCell (X.left (Equiv.sumCompl q)) (Y.left (Equiv.sumCompl q)))
  | some (false,some q) => speed μ
      (momentCell (X.right (Equiv.sumCompl q)) (Y.right (Equiv.sumCompl q)))

lemma requirement_zero (a : A) (r : Request A) :
    Tendsto (requirement X Y a r) atTop (𝓝 0) := by
  rcases r with _|⟨_ | _,_ | q⟩
  · exact recurrence X Y a
  · exact (moment_regular _ _).speed_zero
  · exact (moment_regular _ _).speed_zero
  · exact (cumulant_regular _ _).speed_zero
  · exact (cumulant_regular _ _).speed_zero

lemma ready_of_fast (a : A) (h : ∀ r, Summable (fun n => requirement X Y a r (p n))) :
    Ready X Y a p :=
  ⟨h none,h (some (false,none)),h (some (true,none)),
    fun q => h (some (true,some q)),fun q => h (some (false,some q))⟩

end Subthree.Frob.Tensor.Rooted
