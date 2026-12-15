import Subthree.ResponseCut

/-! Independent signs recover the exact squared Euclidean length by averaging scalar tests. -/
noncomputable section
namespace Subthree.Signs
open Overlaps Real Finset Ent Coins Filter
open scoped Topology
variable {I W V : Type} [Fintype I] [DecidableEq I] [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {A B C p t : ℝ}

def scalar (u : I → ℝ) (z : I → Bool) := ∑ i, u i * sign (z i)

lemma fair_pair (i j : I) :
    (law fair I).mean (fun z => sign (z i) * sign (z j)) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    have he (z : I → Bool) : sign (z i)*sign (z i) = 1 := by unfold sign; split <;> norm_num
    simp [he,Weights.mean_const]
  let f := fun l (k : I) (b : Bool) => if l = k then sign b else 1
  have he (z : I → Bool) : sign (z i) * sign (z j) =
      joint (fun k b => f i k b * f j k b) z := by
    simp only [f,joint,prod_mul_distrib,Fintype.prod_ite_eq]
  simp only [he]
  simp only [mean_joint,h,↓reduceIte]
  apply prod_eq_zero (mem_univ i)
  norm_num [Weights.mean,f,Ne.symm h,fair,sign]

lemma scalar_sq (u : I → ℝ) : (law fair I).mean (fun z => scalar u z ^ 2) = lengthSq u := by
  have he (z : I → Bool) : scalar u z ^ 2 =
      ∑ i, ∑ j, u i * u j * (sign (z i) * sign (z j)) := by
    rw [scalar,pow_two,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  simp only [he,Labels.mean_fin,Weights.mean_scale,fair_pair,lengthSq,pow_two,mul_ite,
    mul_zero,mul_one,sum_ite_eq,mem_univ,ite_true]

end Subthree.Signs
