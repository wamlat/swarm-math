import Subthree.LikelihoodSlopeBound

/-! Sum the tangent bounds. A selector competitive in the one finite direction bounds the full Gaussian entropy. -/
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

def Sample.price (X : Sample) (t : ℝ) :=
  (t^2 * ‖X.v‖^2 + ∑ i, Regular.f (t * X.a i))/2

def Sample.inUnit (X : Sample) := ∀ i, X.a i ∈ Set.Icc (0:ℝ) 1

lemma Sample.capped_unit (X : Sample) : X.capped.inUnit := X.theta_mem

lemma Pick.price_bound (hd : 0 < d) (ht : 0 ≤ t) (hu : t < 1)
    (hx : X.inUnit) (p : ℕ) (z : X.J → ℝ) :
    X.price t ≤ D.rent z t + (priceParameter t p X.params - D.priceResponse z t p) +
      priceTail t p * ‖X.matrix‖^2/2 := by
  have ha := sum_le_sum (s := univ) (fun i _ => slope_bound ht hu (hx i) (D.unit hd i) p)
  simp only [mul_sub,mul_assoc,sum_add_distrib,sum_sub_distrib,← mul_sum] at ha
  rw [Sample.price,rent,X.price_target,priceResponse,Sample.matrix,X.q.norm_sq]
  linarith only [ha,sq_nonneg (t*(‖X.v‖-D.bias z))]

theorem Pick.price_le (hd : 0 < d) (ht : 0 ≤ t) (hu : t < 1)
    (hx : X.inUnit) {z : X.J → ℝ} (hz : ∑ j, (z j)^2 = 1)
    (ha : priceParameter t p X.params ≤ D.priceResponse z t p + ε) :
    X.price t ≤ Regular.cost d t + ε + priceTail t p * ‖X.matrix‖^2/2 := by
  linarith only [D.price_bound hd ht hu hx p z,D.paid hd hz ht hu,ha]

end Chaos

end Subthree.Frob.Residual.Retain
