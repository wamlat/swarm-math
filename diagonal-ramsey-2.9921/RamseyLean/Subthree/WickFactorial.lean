import Subthree.WickWeak

/-! Cancellation of the pairing count against the Taylor denominator. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Wick
variable {A B D J : Type}
variable {I W : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (W i)]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]
  [Fintype J] [DecidableEq J]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {h : HasMoments μ x}
  {v z : Seq (Slots Bool I)} {M c : ℝ}
open Cells

open MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {p : ℕ → Level W} {Y : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y]

lemma coeff_succ (k : ℕ) : coeff (k+1) * (k.factorial * 2^k) = (2*k+1).factorial := by
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2*(k+1) by omega)
  have he := coeff_eq (k+1)
  rw [Nat.factorial_succ,pow_succ,show 2*(k+1) = (2*k+1)+1 by omega,
    Nat.factorial_succ (2*k+1)] at he
  convert he using 1 <;> ring

lemma error_identity (k : ℕ) (y t : ℝ) :
    (coeff (k+1):ℝ) * y^(k+1) * t^(2*(k+1)) / (2*(k+1)-1).factorial =
      y*t^2 * ((y*t^2/2)^k / k.factorial) := by
  have he : ((2*k+1).factorial:ℝ) = (coeff (k+1):ℝ) * (k.factorial * 2^k) := by
    exact_mod_cast (coeff_succ k).symm
  rw [show 2*(k+1)-1 = 2*k+1 by omega,div_pow]
  field_simp
  rw [he]
  ring

lemma scalar_identity (k : ℕ) (y t : ℝ) :
    (((2*k).factorial:ℂ)⁻¹ * ((t:ℂ) * Complex.I)^(2*k)) * ((coeff k:ℂ) * (y:ℂ)) =
    (((-t^2/2)^k / k.factorial * y : ℝ) : ℂ) := by
  have he : ((2*k).factorial:ℂ) = (coeff k:ℂ) * (k.factorial * 2^k) := by
    exact_mod_cast (coeff_eq k).symm
  have hd : ((2*k).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (2*k)
  have hk : (k.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  rw [pow_mul,mul_pow,Complex.I_sq,inv_mul_eq_div]
  push_cast
  rw [div_pow]
  field_simp
  rw [he]
  ring


end Wick

end Subthree.Frob
