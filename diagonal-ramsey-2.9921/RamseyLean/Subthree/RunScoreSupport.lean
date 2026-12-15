import Subthree.RunEdgeSupport

/-! Combine the indicator bound with the error in the fitted column and three moment comparisons. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Residual Residual.Pivot Residual.Retain Tensor
open _root_.Matrix
variable {s : Setting} {P : Plan s} {R : Run P}
variable {i m : ℕ} {j : Bool} {b t ε : ℝ} {S : R.Scores} {C : ℕ → ℝ}
open Cells
variable {E F Z : Projector R.Row}
  {y : ∀ i, R.Row i → Vec (R.quadIndex i)}
open Localize (productRows product_kernel)
variable {T : Event R.Row}
variable {δ : ℝ} {L : ℕ → Level R.Row}

variable {D H : Level R.Row}
variable {k l : ℕ} {α : ℝ} {M : Level R.Row} (G : R.MixedHierarchy E Z j α M)
variable {A : Type} [Fintype A] {p q : ℕ}
open Retain.Chaos
variable (h : H.Finer D) (B : R.CellCharts Z j y δ H i)
open MeasureTheory Regular
variable {f : ScalarTest}
open Regular.Frame
open Ent.Normal (pair_inner pair_norm)
variable {g : ScalarTest} {r c : ℝ} {x z : ℝ → (ℕ → ℝ) → ℝ}

lemma score_support {W V I : Type} [Fintype W] [Fintype I] (μ : Weights W)
    {d C K L F Q J : ℝ} {X : W → Vec I} {Y : W → V → ℝ} {v : V} {u b : Vec I}
    {S : W → ℝ} (he : 0 ≤ ε) (hd : 0 ≤ d) (hk : 0 ≤ K) (hj : J ≤ K)
    (hu : ‖u‖ ≤ C) (hp : ⟪b,u⟫ = L) (hx : ∀ w, ⟪X w,u⟫ = S w)
    (hy : ∀ w, Y w v * S w + S w ≤ d * max 0 (S w) + ε*(1+(S w)^2)) :
    max 0 (L + F - d*Q) ≤
      C*‖b - Residual.response μ X Y v‖ + |μ.mean S - F| +
      d * |μ.mean (fun w => max 0 (S w)) - Q| +
      ε*(1+K+|μ.mean (fun w => (S w)^2) - J|) := by
  have hc := (norm_nonneg _).trans hu
  apply max_le (by positivity)
  have ht := μ.mean_mono hy
  simp only [Weights.mean_add,Weights.mean_scale,Weights.mean_const] at ht
  have ha := (le_abs_self _).trans ((abs_real_inner_le_norm (b - Residual.response μ X Y v) u).trans
    (mul_le_mul_of_nonneg_left hu (norm_nonneg _)))
  rw [inner_sub_left,hp,Residual.response,real_inner_comm u,moment_test] at ha
  have hw (w : W) : ⟪u,X w⟫ = S w := (real_inner_comm _ _).trans (hx w)
  simp only [hw] at ha
  unfold Residual.response
  linarith only [ht,ha,neg_le_abs (μ.mean S-F),
    mul_le_mul_of_nonneg_left (le_abs_self (μ.mean (fun w => max 0 (S w)) - Q)) hd,
    mul_le_mul_of_nonneg_left (le_abs_self (μ.mean (fun w => (S w)^2) - J)) he,
    mul_le_mul_of_nonneg_left hj he]

end Subthree.Run
