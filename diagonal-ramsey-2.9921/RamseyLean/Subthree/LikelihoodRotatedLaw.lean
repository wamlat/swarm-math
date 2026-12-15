import Subthree.LikelihoodLinearUnit

/-! The rotated quadratic coordinates and the normalized linear statistic have the joint law of independent standard normals. -/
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

lemma Sample.rotated_laplace {z : X.J → ℝ} (hz : ∑ j, (z j)^2 = 1)
    (r : ℝ) (a : X.I → ℝ) :
    (∫⁻ w, ENNReal.ofReal (exp (r * X.linear z w + ∑ i, a i * X.rotate w i)) ∂X.law) =
      ENNReal.ofReal (exp ((r^2 + ∑ i, (a i)^2)/2)) := by
  let b := Sum.elim (Ent.Normal.turn X.q.Qᵀᵀ a) (fun j => r*z j)
  have he (w : X.Ω) :
      r * X.linear z w + ∑ i, a i * X.rotate w i = ∑ i, b i * w i := by
    simp only [b,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,linear,rotate,turn_pair,
      mul_sum,mul_assoc]
    exact add_comm _ _
  have ht : r^2 + ∑ i, (a i)^2 = ∑ i, (b i)^2 := by
    simp only [b,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Matrix.transpose_transpose,
      turn_square X.q.ortho,mul_pow,← mul_sum,hz,mul_one]
    exact add_comm _ _
  simp_rw [he,ht]
  exact (standard_coordinates _).laplace b

lemma sum_extension {I : Type} [Fintype I] (e : Fin n ↪ I) (a : Fin n → ℝ)
    (u : I → ℝ) :
    (∑ i, a i * u (e i)) = ∑ i, Function.extend e a 0 i * u i := by
  apply Fintype.sum_of_injective e e.injective
  · intro i hi
    rw [Function.extend_apply' _ _ i hi,Pi.zero_apply,zero_mul]
  intro i
  rw [e.injective.extend_apply]

lemma square_extension {I : Type} [Fintype I] (e : Fin n ↪ I) (a : Fin n → ℝ) :
    (∑ i, (a i)^2) = ∑ i, (Function.extend e a 0 i)^2 := by
  apply Fintype.sum_of_injective e e.injective
  · intro i hi
    rw [Function.extend_apply' _ _ i hi,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0)]
  intro i
  rw [e.injective.extend_apply]

end Chaos

end Subthree.Frob.Residual.Retain
