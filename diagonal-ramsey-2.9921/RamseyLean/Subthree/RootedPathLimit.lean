import Subthree.RootedUniversalSequence

/-! A common definition of the limiting table and almost sure vanishing of summable discrepancies. -/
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

def Trajectory.atLimit (H : Table W) := pointLimit (D.read H)

theorem Trajectory.limit_ae [IsFiniteMeasure ρ] (h : RegularTable μ H)
    (hf : FastTable μ p H) :
    ∀ᵐ z ∂ρ, Tendsto (fun n => D.read H n z) atTop (𝓝 (D.atLimit H z)) :=
  (D.dominated h hf).limit

theorem Trajectory.error_ae [IsFiniteMeasure ρ]
    (hs : Summable fun n => magnitude μ H (p n)) :
    ∀ᵐ z ∂ρ, Tendsto (fun n => D.read H n z) atTop (𝓝 0) := by
  have ht : Summable fun n => ∫ z, |D.read H n z| ∂ρ := by
    have he (n) : (∫ z, |D.read H n z| ∂ρ) = magnitude μ H (p n) :=
      D.law n (fun a b => |H (p n) a b|)
    simp only [he]
    exact hs
  have hv := sum_majorant (F₁ := D.read H)
    (fun n => D.read_meas n _) (D.integrable _) ht
  filter_upwards [hv.1] with z hz
  exact (summable_abs_iff.mp hz).tendsto_atTop_zero

end Subthree.Frob.Tensor.Rooted
