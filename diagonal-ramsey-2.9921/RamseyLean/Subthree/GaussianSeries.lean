import Subthree.ProductCode

/-! The coherent-state expansion in one real coordinate. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Coupling
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {a b c d t s ℓ r : ℝ}
  {p q : I → ℝ} {f g : J → ℝ}
  {M R S X Y Z : Matrix W W ℝ} {u v : Vec W}

def atom (a : ℝ) (m : ℕ) := exp (-(a^2)/2) * a^m/√(m.factorial:ℝ)

lemma atom_pair (a b : ℝ) (m : ℕ) :
    atom a m * atom b m = exp (-(a^2)/2-b^2/2) * ((a*b)^m/m.factorial) := by
  unfold atom
  rw [div_mul_div_comm,Real.mul_self_sqrt (by positivity),mul_mul_mul_comm,← exp_add,
    ← mul_pow,sub_eq_add_neg,neg_div,neg_div]
  ring

lemma atom_series (a b : ℝ) :
    HasSum (fun m => atom a m*atom b m) (exp (-((a-b)^2)/2)) := by
  have hh : HasSum (fun m : ℕ => (a*b)^m/m.factorial) (exp (a*b)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  simp only [atom_pair,show -((a-b)^2)/2 = (-(a^2)/2-b^2/2)+a*b by ring,exp_add]
  simpa only [exp_add] using hh.mul_left (exp (-(a^2)/2-b^2/2))

lemma atom_total (a : ℝ) : HasSum (fun m => atom a m ^ 2) 1 := by
  simpa only [sq,sub_self,zero_mul,neg_zero,zero_div,exp_zero] using atom_series a a

lemma atom_shift (a : ℝ) (m : ℕ) :
    atom a (m+1)^2*((m+1:ℕ):ℝ) = a^2*atom a m^2 := by
  rw [sq,atom_pair,sq (atom a m),atom_pair,Nat.factorial_succ,pow_succ]
  push_cast
  have hf : (m.factorial:ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma atom_mean (a : ℝ) : HasSum (fun m : ℕ => atom a m^2*(m:ℝ)) (a^2) := by
  rw [← hasSum_nat_add_iff' 1]
  simpa only [atom_shift,sum_range_one,Nat.cast_zero,mul_zero,sub_zero,mul_one]
    using (atom_total a).mul_left (a^2)


end Coupling

end Subthree.Frob
