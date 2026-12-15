import Subthree.CoinProduct

/-! Integrate out every coordinate except one, including when
the weight function vanishes identically on an entire fibre. -/
noncomputable section
namespace Subthree.Coins
open Overlaps Real Finset Ent
variable {I : Type} [Fintype I] [DecidableEq I]
  {β : Weights Bool} {h : I → Bool → ℝ} {p B : ℝ} {w : I → ℝ}

def hit (β : Weights Bool) (g : Bool → ℝ) := β.mean (fun b => bit b * g b)

lemma marked_mass (β : Weights Bool) (h : I → Bool → ℝ) (l : I) :
    (law β I).mean (joint (mark h l)) =
      hit β (h l) * ∏ i ∈ univ.erase l, β.mean (h i) := by
  rw [mean_joint,← mul_prod_erase _ _ (mem_univ l)]
  congr 1
  · unfold hit
    apply congrArg β.mean
    funext b
    simp [mark]
  apply prod_congr rfl
  intro i hi
  apply congrArg β.mean
  funext b
  simp only [mark,(mem_erase.mp hi).1.symm,ite_false]

lemma mark_eq {l : I} {r : ℝ} (he : hit β (h l) = r * β.mean (h l)) :
    (law β I).mean (joint (mark h l)) = r * (law β I).mean (joint h) := by
  rw [marked_mass,he,mul_assoc,mean_joint,mul_prod_erase _ (fun i => β.mean (h i)) (mem_univ l)]

lemma mark_le (hn : ∀ i b, 0 ≤ h i b) {l : I} {r : ℝ}
    (he : hit β (h l) ≤ r * β.mean (h l)) :
    (law β I).mean (joint (mark h l)) ≤ r * (law β I).mean (joint h) := by
  rw [marked_mass,mean_joint,← mul_prod_erase _ (fun i => β.mean (h i)) (mem_univ l),← mul_assoc]
  exact mul_le_mul_of_nonneg_right he (prod_nonneg fun i _ => β.mean_nonneg (hn i))

omit [DecidableEq I] [Fintype I] in
lemma mark_trivial {g : Bool → ℝ} (hn : ∀ b, 0 ≤ g b) : hit β g ≤ β.mean g :=
  β.mean_mono fun b => mul_le_of_le_one_left (hn b) (bit_le b)

end Subthree.Coins
