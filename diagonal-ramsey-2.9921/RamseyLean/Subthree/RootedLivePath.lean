import Subthree.RootedRenamePath

/-! Almost every trajectory sees labels of positive limiting probability at every finite level. -/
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

def Trajectory.Live (z : Z) := ∀ n,
  prob μ ((p n).event (D.left n z)) ≠ 0 ∧ prob μ ((p n).event (D.right n z)) ≠ 0

theorem Trajectory.live_ae [IsFiniteMeasure ρ] : ∀ᵐ z ∂ρ, D.Live z := by
  apply ae_all_iff.mpr
  intro n
  let H : Table W := fun P i j =>
    if (P.law μ).mass i * (P.law μ).mass j = 0 then 1 else 0
  have h : (∫ z, D.read H n z ∂ρ) = 0 := by
    unfold read
    rw [D.law,Weights.avg]
    apply sum_eq_zero
    intro a _
    apply sum_eq_zero
    intro b _
    unfold H
    split
    · rename_i he; rw [he,zero_mul]
    · rw [mul_zero]
  have hn : 0 ≤ D.read H n := by
    intro z
    simp only [Pi.zero_apply,read,H]
    split <;> norm_num
  filter_upwards [(integral_eq_zero_iff_of_nonneg hn (D.integrable H n)).mp h] with z hz
  simp [read,H] at hz
  exact hz

end Subthree.Frob.Tensor.Rooted
