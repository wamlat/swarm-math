import Subthree.WitnessPairCost

/-! Decompose a weighted product into its constant, linear, central quadratic and remaining terms. -/
noncomputable section
namespace Subthree
open Real Finset

namespace Expansion
variable {A : Type} [DecidableEq A] {S : Finset A} {x : A → ℝ}
  {k : ℕ} {B u M b : ℝ}

lemma quad_erase (S : Finset A) (x : A → ℝ) :
    quad S x = (∑ r ∈ S, ∑ t ∈ S.erase r, x r * x t)/2 := by
  rw [quad_pairs]
  congr 1
  apply sum_congr rfl
  intro r hr
  rw [← add_sum_erase S _ hr]
  simp only [↓reduceIte,zero_add]
  apply sum_congr rfl
  intro t ht
  exact ite_eq_right (mem_erase.mp ht).1.symm

lemma weighted (S : Finset A) (x : A → ℝ) (p : Prop) (a d : ℝ)
    (hd : d = a*Sampling.hit p) :
    a * full S x =
      a*1 + (∑ r ∈ S, a*x r) +
        (∑ r ∈ S, ∑ t ∈ S.erase r, d*(x r*x t)) * (1/2) +
        a * rest S x p := by
  rw [rest,second,quad_erase,hd]
  simp only [← mul_sum]
  ring

lemma sum_pairs {k : ℕ} (z : Fin k → Fin k → ℝ) (hb : 0 ≤ b)
    (hz : ∀ r t, r ≠ t → -b ≤ z r t) :
    -(k*(k*b)) ≤ (∑ r, ∑ t ∈ univ.erase r, z r t) * (1/2) := by
  have h (r) : -(k*b) ≤ ∑ t ∈ univ.erase r, z r t := by
    apply le_trans _ (sum_le_sum fun t ht => hz r t (mem_erase.mp ht).1.symm)
    rw [sum_const,nsmul_eq_mul,mul_neg]
    exact neg_le_neg (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((card_le_univ _).trans_eq (Fintype.card_fin _))) hb)
  have he := sum_le_sum (s := univ) (fun r _ => h r)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at he
  linarith only [he,show 0 ≤ (k:ℝ)*(k*b) by positivity]


end Expansion

end Subthree
