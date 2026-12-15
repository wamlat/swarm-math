import Subthree.LikelihoodUpperPower

/-! A common rate for linear and centered quadratic exponentials under a Euclidean size bound. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}
open MeasureTheory ProbabilityTheory Regular Regular.Frame
open Ent (HasMean)
open Ent.Normal (turn turn_law turn_meas stretch slide surplus gain)
variable {I J K Ω : Type} [Fintype I] [Fintype J] [Fintype K] [MeasurableSpace Ω]
  {μ : Measure Ω} {x r d : ℝ} {a : I → ℝ}
variable {f₁ f₂ : Ω → ℝ} {M N : ℝ}
variable {v : I → ℝ} {b : Vec I} {T : Matrix I I ℝ}

def rate (L : ℝ) := 1/(4*(L+1))

def envelope (L : ℝ) := exp (4*(rate L)^2*L^2)

lemma rate_pos (hL : 0 ≤ L) : 0 < rate L := by unfold rate; positivity

lemma rate_le (hL : 0 ≤ L) (hr : |r| = rate L) (hx : |x| ≤ L) : 2*r*x ≤ 1/2 := by
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),hr]
  apply (mul_le_mul_of_nonneg_left hx (mul_nonneg (by norm_num) (rate_pos hL).le)).trans
  unfold rate
  field_simp
  linarith

lemma square_log_bound (hL : 0 ≤ L) (hr : |r| = rate L) (hx : |x| ≤ L) :
    Regular.f (2*r*x) ≤ 8*(rate L)^2*x^2 := by
  have he := rate_le hL hr hx
  apply (fee_upper (show 2*r*x < 1 by linarith)).trans
  apply (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num : (0:ℝ) < 1/2)
    (show 1/2 ≤ 1 - 2*r*x by linarith)).trans_eq
  rw [← hr,sq_abs]
  ring

lemma entry_le {a : I → ℝ} (hL : 0 ≤ L) (h : ∑ i, (a i)^2 ≤ L^2) (i : I) : |a i| ≤ L := by
  apply le_of_sq_le_sq _ hL
  rw [sq_abs]
  exact (single_le_sum (f := fun i => (a i)^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans h

end Chaos

end Subthree.Frob.Residual.Retain
