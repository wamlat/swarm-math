import Subthree.LikelihoodPick

/-! Compute the weighted means of arbitrary affine scores and of the finite price directions. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}
open MeasureTheory ProbabilityTheory Regular Regular.Frame
variable {ε δ b c M r : ℝ} {p₁ p₂ e e' h : ScalarTest}
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {v : Vec J} {T : Matrix I I ℝ}
  {φ : ℝ → ℝ}
open Quad (vectorize flatten)
open Ent.Normal (pair_inner)
variable {P : Matrix I I ℝ} {S : Vec (I × I)}
open Ent.Normal (positive_pair axes_pair axes_positive)
variable {d : ℝ} (X : Sample)
open Ent (HasMean)
variable {k : ℕ}
variable {l : Filter Sample} {Y : Matrix I I ℝ}
variable {p' : ℕ} {a : ℝ}
open Ent.Normal (turn turn_meas turn_pair turn_square)
open scoped ENNReal
variable {z : X.J → ℝ} {s₀ : ℝ}
variable {X} {w : X.Ω → ℝ}
variable (D : Pick X d)

theorem Pick.cross (hd : 0 < d) (z : X.J → ℝ) (c r : ℝ) (e : A → X.I) (a : A → ℝ) :
    HasMean X.law (fun w => D.H w *
      (c + r * X.linear z w + ∑ i, a i * X.centered (e i) w))
      (d * (c + r * D.bias z + ∑ i, a i * D.theta (e i))) := by
  have h₁ := (D.mass.scale c).add ((D.direction hd z).scale r)
  have h₂ := HasMean.total fun i => (D.coordinate hd (e i)).scale (a i)
  apply (h₁.add h₂).congr
  · intro w
    simp only [mul_add,mul_sum]
    congr 1
    · ring
    exact sum_congr rfl fun _ _ => by ring
  simp only [mul_add,mul_sum]
  congr 1
  · ring
  exact sum_congr rfl fun _ _ => by ring

def Pick.priceResponse (z : X.J → ℝ) (t : ℝ) (p : ℕ) :=
  t^2 * ‖X.v‖ * D.bias z + ∑ i, priceSlope t p (X.a i) * D.theta i

lemma Pick.price_cross (hd : 0 < d) (t c : ℝ) (p : ℕ) {z : X.J → ℝ}
    (hz : ∀ j, ‖X.v‖ * z j = X.v j ()) :
    HasMean X.law (fun w => D.H w * X.eval (priceTest t p c) w)
      (d * (c + D.priceResponse z t p)) := by
  simp only [X.price_eval t c p hz,priceResponse,← add_assoc]
  exact D.cross hd z c _ id (fun i => priceSlope t p (X.a i))

end Chaos

end Subthree.Frob.Residual.Retain
