import Subthree.RootedEventLimit

/-! Observation paths on any realization of the limiting pair of row types. -/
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

structure Trajectory (μ : ∀ i, Weights (W i)) (p : ℕ → Level W) (ρ : Measure Z) where
  nested : Monotone p
  left : ∀ n, Z → (p n).Label
  right : ∀ n, Z → (p n).Label
  read_meas : ∀ n (V : (p n).Label → (p n).Label → ℝ),
    Measurable fun z => V (left n z) (right n z)
  law : ∀ n (V : (p n).Label → (p n).Label → ℝ),
    (∫ z, V (left n z) (right n z) ∂ρ) = ((p n).law μ).avg V
  follows : ∀ m n (t : (p n).Label → (p m).Label),
    (∀ i w, t ((p n).tag i w) = (p m).tag i w) →
    ∀ᵐ z ∂ρ, t (left n z) = left m z ∧ t (right n z) = right m z

variable (D : Trajectory μ p ρ)

def Trajectory.read (H : Table W) (n : ℕ) (z : Z) := H (p n) (D.left n z) (D.right n z)

lemma Trajectory.integrable [IsFiniteMeasure ρ] (H : Table W) (n : ℕ) :
    Integrable (D.read H n) ρ := by
  apply Integrable.of_bound (D.read_meas n _).aestronglyMeasurable
    (∑ i, ∑ j, ‖H (p n) i j‖)
  apply Eventually.of_forall
  intro z
  exact (single_le_sum (f := fun j => ‖H (p n) (D.left n z) j‖)
    (fun _ _ => norm_nonneg _) (mem_univ (D.right n z))).trans
    (single_le_sum (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_univ (D.left n z)))

end Subthree.Frob.Tensor.Rooted
