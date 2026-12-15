import Subthree.LikelihoodPolyRing

/-! Finite summation and polynomial forms of the Hermite coefficients and the logarithmic derivative. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}

lemma Poly.div (hf : Poly f) (r : ℝ) : Poly (fun s τ u => f s τ u / r) := by
  simpa only [div_eq_mul_inv] using hf.mul (Poly.fixed r⁻¹)

lemma Poly.sum {L : Type} (D : Finset L) {F : L → ScalarTest} (h : ∀ k ∈ D, Poly (F k)) :
    Poly (fun s τ u => ∑ k ∈ D, F k s τ u) := by
  induction D using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Poly.fixed 0
  | @insert a D ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun k hk => h k (mem_insert_of_mem hk))

lemma Poly.hermite_coeff (n : ℕ) : Poly (fun s _ u => hermite (u 0) s n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact Poly.fixed 1
  | one => exact Poly.obs 0
  | more n h₀ h₁ =>
    exact ((Poly.obs 0).mul h₁).sub (((Poly.fixed (n+1:ℝ)).mul (Poly.param none)).mul h₀)

lemma Poly.log_coeff (k : ℕ) : Poly (fun _ τ u => slope (fun i => u (i+1)) τ k) := by
  cases k with
  | zero =>
    simp only [slope,Nat.cast_zero,zero_add,zero_mul,add_zero,one_mul]
    exact Poly.obs 1
  | succ k =>
    exact ((Poly.fixed ((↑(k+1:ℕ):ℝ)+1)).mul (Poly.obs (k+1+1))).add
      ((Poly.fixed (↑(k+1:ℕ):ℝ)).mul (Poly.param (some k)))

end Chaos

end Subthree.Frob.Residual.Retain
