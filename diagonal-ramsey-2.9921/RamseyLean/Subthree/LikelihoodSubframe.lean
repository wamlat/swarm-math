import Subthree.LikelihoodRotatedLaw

/-! Use a sign choice on the linear direction and any subset of the quadratic coordinates, keeping the same sample space. -/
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

def Sample.frame {z : X.J → ℝ} (hz : ∑ j, (z j)^2 = 1) (e : Fin n ↪ X.I)
    {r : ℝ} (hr : r^2 = 1) : Regular.Frame n where
  Ω := X.Ω
  space := inferInstance
  μ := X.law
  prob := inferInstance
  Z w := r * X.linear z w
  W i w := X.rotate w (e i)
  measZ := measurable_const.mul (X.linear_meas z)
  measW i := X.rotate_meas (e i)
  law v a := by
    simp_rw [← mul_assoc v r,sum_extension e a,square_extension e a]
    have ht := X.rotated_laplace hz (v*r) (Function.extend e a 0)
    rw [mul_pow,hr,mul_one] at ht
    exact ht

def Sample.centered (i : X.I) (w : X.Ω) := 1 - (X.rotate w i)^2

lemma Sample.quadratic_reading (p : ℕ) (w : X.Ω) :
    -reading X.v X.matrix w (p+1) = ∑ i, (X.a i)^(p+1) * X.centered i w := by
  rw [reading,Sample.matrix,← X.q.poly_power,center_axes,centeredSquares,← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [centered,rotate,← mul_neg,neg_sub]

end Chaos

end Subthree.Frob.Residual.Retain
