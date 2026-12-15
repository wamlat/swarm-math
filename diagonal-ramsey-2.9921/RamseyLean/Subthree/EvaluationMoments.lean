import Subthree.TensorMean

/-! Evaluation moments by tensor powers. Cauchy–Schwarz once in the
power space gives control of every even moment. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
namespace Tensor

open Overlaps
variable {W V : Type} [Fintype W] [Fintype V]
  (μ : Weights W) (T : W → Vec I)

def evaluation (z : Vec I) (r : ℕ) := μ.mean fun i => ⟪z,T i⟫ ^ r

def gramMoment (r : ℕ) := μ.avg fun i j => kernel T i j ^ r

def tensorPower (r : ℕ) (z : Vec I) := word (fun _ : Fin r => z)

lemma power_scalar (r : ℕ) (z y : Vec I) :
    ⟪tensorPower r z,tensorPower r y⟫ = ⟪z,y⟫ ^ r := by
  rw [tensorPower,tensorPower,word_power,Fintype.card_fin]

lemma power_norm (r : ℕ) (z : Vec I) :
    ‖tensorPower r z‖ = ‖z‖ ^ r := by
  rw [tensorPower,word_norm,prod_const,card_univ,Fintype.card_fin]

def powerMean (r : ℕ) := meanVec μ fun i => tensorPower r (T i)

lemma power_test (z : Vec I) (r : ℕ) :
    ⟪tensorPower r z,powerMean μ T r⟫ = evaluation μ T z r := by
  simp only [powerMean,mean_test,power_scalar,evaluation]

lemma power_square (r : ℕ) : ‖powerMean μ T r‖^2 = gramMoment μ T r := by
  simp only [powerMean,mean_square,gramMoment,Weights.avg,kernel,power_scalar]

lemma evaluation_bound (z : Vec I) (r : ℕ) :
    evaluation μ T z r ^ 2 ≤ (‖z‖^r)^2 * gramMoment μ T r := by
  have h := norm_inner_le_norm (𝕜 := ℝ) (tensorPower r z) (powerMean μ T r)
  have ht := pow_le_pow_left₀ (norm_nonneg _) h 2
  rwa [power_test, Real.norm_eq_abs,sq_abs,mul_pow,power_norm,power_square] at ht

lemma evaluation_lower (z : Vec I) (s : ℕ) :
    evaluation μ T z 2 ^ (2*s) ≤ evaluation μ T z (2*s)^2 := by
  have h := Observe.mean_power μ (fun i => sq_nonneg ⟪z,T i⟫) s
  rw [mul_comm 2 s,pow_mul]
  simp only [evaluation, mul_comm s 2, pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (μ.mean_nonneg fun i => sq_nonneg _) _) h _

end Tensor
end Subthree.Frob
