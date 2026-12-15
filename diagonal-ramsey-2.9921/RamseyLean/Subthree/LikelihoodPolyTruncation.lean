import Subthree.LikelihoodPolySum

/-! All fixed powers of the likelihood truncation use only bounded trace parameters and the centered measurements. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}

lemma Poly.covariance_coeff (n : ℕ) :
    Poly (fun _ τ u => covarianceCoeff (fun i => u (i+1)) τ n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp only [covarianceCoeff]; exact Poly.fixed 1
    | succ n =>
      simp only [covarianceCoeff]
      apply Poly.div
      apply (Poly.fixed (-1/2)).mul
      exact Poly.sum _ (F := fun d _ τ u => slope (fun i => u (i+1)) τ d *
        covarianceCoeff (fun i => u (i+1)) τ (n-d))
        fun d _ => (Poly.log_coeff d).mul (ih (n-d) (by omega))

lemma Poly.bidegree (p q : ℕ) : Poly (fun s τ u => likelihoodCoeff s τ u p q) :=
  ((Poly.hermite_coeff p).div p.factorial).mul (Poly.covariance_coeff q)

lemma Poly.degree (n : ℕ) : Poly (fun s τ u => degreeCoeff s τ u n) :=
  Poly.sum (range (n+1)) (F := fun p s τ u => likelihoodCoeff s τ u p (n-p))
    (fun _ _ => Poly.bidegree _ _)

lemma Poly.truncated (t : ℝ) (m : ℕ) : Poly (fun s τ u => truncation s τ u t m) :=
  Poly.sum (range (m+1)) (F := fun n s τ u => t^n * degreeCoeff s τ u n)
    (fun n _ => (Poly.fixed _).mul (Poly.degree n))

end Chaos

end Subthree.Frob.Residual.Retain
