import Subthree.GramEnvelope

/-! Control every Gram moment of a sum without any independence of its summands. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open Tensor Overlaps Coupling

variable {I J K L W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : V → Vec J}
  {Z : Matrix L K ℝ} {a b c d : ℝ} {e : I × J ≃ K}

open Residual
variable {u v : W → Vec I} {G H : ℕ → ℝ} {p : ℕ} {N M L₀ : ℝ}

lemma power_double (x : ℝ) (p : ℕ) : x^p ≤ 1+x^(2*p) := by
  rw [Nat.mul_comm 2 p,pow_mul]
  nlinarith only [sq_nonneg (x^p-1),sq_nonneg (x^p)]

lemma even_add (x y : ℝ) (p : ℕ) :
    (x+y)^(2*p) ≤ 2^(2*p)*(x^(2*p)+y^(2*p)) := by
  have hf : |x+y| ≤ 2*max |x| |y| := by
    rw [two_mul]
    exact (abs_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  have he (z : ℝ) : |z|^(2*p) = z^(2*p) := by rw [pow_mul,sq_abs,pow_mul]
  have hh := pow_le_pow_left₀ (abs_nonneg _) hf (2*p)
  rw [he,mul_pow] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← he x,← he y]
  rcases le_total |x| |y| with h|h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (by positivity)

def sumEnvelope (G H : ℕ → ℝ) (p : ℕ) :=
  1+2^(2*p)*(2^(2*p)*(G (2*p)+(G (2*p)+H (2*p))) +
    2^(2*p)*((H (2*p)+G (2*p))+H (2*p)))

lemma Envelope.add (hu : Envelope μ u G) (hv : Envelope μ v H) :
    Envelope μ (fun w => u w + v w) (sumEnvelope G H) := by
  intro p
  have he (i j : W) := (power_double ⟪u i+v i,u j+v j⟫ p)
  simp only [inner_add_right,inner_add_left] at he
  have ha := μ.avg_mono (fun i j => (he i j).trans
    (add_le_add le_rfl ((even_add _ _ p).trans
      (mul_le_mul_of_nonneg_left (add_le_add (even_add _ _ p) (even_add _ _ p))
        (by positivity)))))
  simp only [Weights.avg_add,Weights.avg_scale,Weights.avg_const] at ha
  simp only [gramMoment,kernel,inner_add_right,inner_add_left]
  apply ha.trans
  have hab := (mixed_power μ u v (2*p)).trans (add_le_add (hu _) (hv _))
  have hba := (mixed_power μ v u (2*p)).trans (add_le_add (hv _) (hu _))
  have hn : (0:ℝ) ≤ 2^(2*p) := by positivity
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (hu _) (hba.trans_eq (add_comm _ _))) hn)
    (mul_le_mul_of_nonneg_left (add_le_add (hab.trans_eq (add_comm _ _)) (hv _)) hn)) hn)

end Slots

end Subthree.Frob
