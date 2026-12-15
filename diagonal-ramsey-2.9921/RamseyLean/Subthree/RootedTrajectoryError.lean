import Subthree.RootedTrajectory

/-! The expected absolute increment is at most the square root of the remaining energy. -/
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

lemma absolute_le (μ : ∀ i, Weights (W i)) (P : Level W) (V : P.Label → P.Label → ℝ) :
    ((P.law μ).avg fun a b => |V a b|)^2 ≤ square μ P V := by
  rw [square,← Wick.squared_mean,← Wick.squared_mean]
  have ht := Variation.cs (Wick.squared (P.law μ)) (fun x => |V x.1 x.2|) (fun _ => 1)
  simpa only [mul_one,one_pow,sq_abs,Weights.mean_const] using! ht

lemma Trajectory.increment (h : RegularTable μ H) (n : ℕ) :
    (∫ z, |D.read H n z - D.read H (n+1) z| ∂ρ) ≤ √(gapToSup μ H (p n)) := by
  obtain ⟨t,ht⟩ := (show (p (n+1)).Finer (p n) from D.nested n.le_succ)
  let V := fun a b => H (p (n+1)) a b - H (p n) (t a) (t b)
  have he : (∫ z, |D.read H n z - D.read H (n+1) z| ∂ρ) =
      ((p (n+1)).law μ).avg fun a b => |V a b| := by
    rw [← D.law]
    apply integral_congr_ae
    filter_upwards [D.follows _ _ t ht] with z hz
    simp only [V,hz,Trajectory.read,abs_sub_comm]
  rw [he]
  exact Real.le_sqrt_of_sq_le ((absolute_le μ _ V).trans (h.control ht))

def FastTable (μ : ∀ i, Weights (W i)) (p : ℕ → Level W) (H : Table W) :=
  Summable (fun n => √(gapToSup μ H (p n)))

theorem Trajectory.dominated [IsFiniteMeasure ρ] (h : RegularTable μ H)
    (hf : FastTable μ p H) : Dominated ρ (D.read H) := by
  apply dominated_of_steps (fun n => D.read_meas n _) (D.integrable _)
  exact Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => abs_nonneg _)
    (D.increment h) hf

end Subthree.Frob.Tensor.Rooted
