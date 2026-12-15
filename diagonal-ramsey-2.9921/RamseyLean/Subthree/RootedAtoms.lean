import Subthree.RootedPathRecurrence

/-! Integrals on a pair of finite labels are computed by the corresponding graph rectangle. -/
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

def Trajectory.atom (n : ℕ) (a b : (p n).Label) :=
  {z | D.left n z = a ∧ D.right n z = b}

lemma Trajectory.atom_meas (n : ℕ) (a b : (p n).Label) : MeasurableSet (D.atom n a b) := by
  have ht := D.read_meas n (fun i j => if i = a ∧ j = b then (1:ℝ) else 0)
  have he := ht (measurableSet_singleton (1:ℝ))
  simpa [atom,Set.preimage,ite_eq_left_iff] using he

theorem Trajectory.atom_integral (H : Table W) {n m : ℕ} (h : n ≤ m) (a b : (p n).Label) :
    (∫ z in D.atom n a b, D.read H m z ∂ρ) =
      rectangle μ ((p n).event a) ((p n).event b) (p m) (H (p m)) := by
  obtain ⟨t,ht⟩ := (show (p m).Finer (p n) from D.nested h)
  rw [← integral_indicator (D.atom_meas n a b),
    rectangle_visible _ _ _ (visible_event ht a) (visible_event ht b),← Weights.avg_rows,
    ← D.law]
  apply integral_congr_ae
  filter_upwards [D.follows n m t ht] with z hz
  by_cases h₁ : D.left n z = a <;> by_cases h₂ : D.right n z = b <;>
    simp [Set.indicator,atom,read,hz,h₁,h₂]

end Subthree.Frob.Tensor.Rooted
