import Subthree.LikelihoodSineTaylor

/-! A single even monomial bounds the squared error at every real argument. -/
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

def sineRemainder (r : ℝ) (k : ℕ) (x : ℝ) :=
  (r^k/(k.factorial:ℝ))^2 * x^(2*k)

lemma sine_error (r : ℝ) (n : ℕ) (x : ℝ) :
    (Real.sin (r*x) - sineSum n (r*x))^2 ≤ sineRemainder r (n+1) x := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (sineSum_error n (r*x)) 2
  rw [sq_abs,div_pow,pow_right_comm (|r*x|),sq_abs,mul_pow,mul_pow] at h
  unfold sineRemainder
  rw [div_pow,pow_right_comm r (n+1) 2,pow_mul]
  exact h.trans_eq (by ring)

lemma Poly.sineSum (r : ℝ) (n d : ℕ) :
    Poly (fun _ _ u => Chaos.sineSum n (r*u d)) := by
  exact Poly.sum (range (n+1)) (F := fun k _ _ u =>
    (k.factorial:ℝ)⁻¹ * (r*u d)^k * iteratedDeriv k Real.sin 0) (fun k _ =>
      ((Poly.fixed _).mul (((Poly.fixed r).mul (Poly.obs d)).pow k)).mul (Poly.fixed _))

lemma Poly.sineRemainder (r : ℝ) (k d : ℕ) :
    Poly (fun _ _ u => Chaos.sineRemainder r k (u d)) :=
  (Poly.fixed _).mul ((Poly.obs d).pow (2*k))

end Chaos

end Subthree.Frob.Residual.Retain
