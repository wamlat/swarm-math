import Subthree.RunLinearScore

/-! Represent the negative centered measurement of a positive power in feature space. Its coefficient pairing is the trace of the next power. -/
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

def powerVector (J : Type) (T : Matrix I I ℝ) (p : ℕ) : Vec (Feature I J) :=
  (2:ℝ) • packCoeff 0 (vectorize (-(T^(p+1))))

lemma powerVector_bound (J : Type) [Fintype J] (T : Matrix I I ℝ) (p : ℕ) :
    ‖powerVector J T p‖ ≤ 2 * ‖T‖^(p+1) := by
  rw [powerVector,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ (frobenius_power _ _)
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),pack_norm,Quad.vectorize_norm,norm_neg,norm_zero]
  nlinarith [sq_nonneg ‖T^(p+1)‖]

lemma powerVector_input (hp : IsProj P) (ht : P * T = T) (u : Vec I) (v : Vec J)
    (r : ℝ) (p : ℕ) :
    ⟪feature r P u v,powerVector J T p⟫ =
      -(√r * ⟪u,T^(p+1)*u⟫ - (T^(p+1)).trace) := by
  have hh : P*T^(p+1) = T^(p+1) := by rw [pow_succ',← Matrix.mul_assoc,ht]
  have hd : T^(p+1) = -flatten (vectorize (-(T^(p+1)))) := (neg_neg _).symm
  rw [powerVector,real_inner_smul_right,first_identity hd hp hh,inner_zero_right]
  ring

lemma powerVector_pair (ht : Tᵀ = T) (he : T = -flatten S) (v : Vec J) (p : ℕ) :
    ⟪packCoeff v S,powerVector J T p⟫ = powerTrace T (p+1) := by
  have hs : flatten S = -T := by rw [he,neg_neg]
  rw [powerVector,real_inner_smul_right,packCoeff,packCoeff,pair_inner,pair_inner,
    inner_zero_right,inner_zero_right,zero_add,zero_add,real_inner_smul_left,
    real_inner_smul_right,← flat_inner (Equiv.refl _)]
  change 2 * (1/√2 * (1/√2 * ⟪flatten S,-(T^(p+1))⟫)) = _
  rw [hs,inner_neg_left,inner_neg_right,neg_neg,inner_trace,ht,powerTrace,
    pow_succ' T (p+1),← mul_assoc (1/√2) (1/√2),← sq,div_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

end Chaos

end Subthree.Frob.Residual.Retain
