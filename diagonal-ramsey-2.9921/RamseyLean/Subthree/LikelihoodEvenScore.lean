import Subthree.LikelihoodReadingMean

/-! Subtracting the trace from a negative centered even power gives a nonpositive quadratic score. -/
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

def evenTest (k : ℕ) : ScalarTest :=
  fun _ τ u => -u (2*k+1+1) + (-1)*τ (2*k+1)

lemma Sample.even_value (w : X.I ⊕ X.J → ℝ) (k : ℕ) :
    standardTest (evenTest k) X.v X.matrix w =
      -⟪Tensor.vec (fun i => w (.inl i)),X.matrix^(2*k+2)*Tensor.vec (fun i => w (.inl i))⟫ := by
  rw [standardTest,evenTest,reading,centerForm,powerTrace]
  ring

lemma Sample.even_nonpos (w : X.I ⊕ X.J → ℝ) (k : ℕ) :
    standardTest (evenTest k) X.v X.matrix w ≤ 0 := by
  rw [X.even_value,show 2*k+2 = k+1+(k+1) by omega,pow_add,Matrix.mul_assoc,real_inner_comm,move_left,
    Matrix.transpose_pow,X.symm,real_inner_self_eq_norm_sq]
  exact neg_nonpos.mpr (sq_nonneg _)

lemma Sample.even_mean (k : ℕ) :
    gaussianMean (evenTest k) X.v X.matrix = -powerTrace X.matrix (2*k+1) := by
  have hm := quadratic_mean X.v X.q X.a (2*k+1)
  have ht := (hm.scale (-1)).add (HasMean.const _ ((-1)*powerTrace X.matrix (2*k+1)))
  exact (ht.congr (g := standardTest (evenTest k) X.v X.matrix)
    (fun w => by simp only [standardTest,evenTest,Sample.matrix,neg_one_mul]) (by ring :
      (-1:ℝ)*0 + (-1)*powerTrace X.matrix (2*k+1) = -powerTrace X.matrix (2*k+1))).value

end Chaos

end Subthree.Frob.Residual.Retain
