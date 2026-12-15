import Subthree.PackingCoefficient

/-! A product on disjoint slots acts by subset convolution. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

variable {A : Type} [DecidableEq A]
  {B C S U V : Finset A} {P Q R : Finset (Finset A)}
  {a b : ℝ} {f g β γ : Finset A → ℝ}

lemma summand_split (β f : Finset A → ℝ) (S : Finset A) (R : Finset (Finset A)) :
    summand β f S R =
    ∑ U ∈ S.powerset, summand β base U R * f (S \ U) := by
  by_cases h : Fits S R
  · rw [sum_eq_single_of_mem (covered R) (mem_powerset.mpr h.inside)]
    · have hr : Fits (covered R) R := ⟨h.valid,h.disjoint,Subset.rfl⟩
      rw [summand_base,ite_eq_left ⟨hr,rfl⟩,summand,ite_eq_left h]
    · intro U _ hu
      simp [summand_base,Ne.symm hu]
  · rw [summand,ite_eq_right h]
    symm
    apply sum_eq_zero
    intro U hu
    have hn : ¬ Fits U R := fun hh => h (hh.mono (mem_powerset.mp hu))
    simp [summand,hn]

lemma act_split (β f : Finset A → ℝ) (P : Finset (Finset A)) (S : Finset A) :
    act β P f S = ∑ U ∈ S.powerset, coeff β P U * f (S \ U) := by
  conv_lhs =>
    rw [act]
    arg 2
    ext R
    rw [summand_split]
  rw [sum_comm]
  simp only [coeff,act,sum_mul]

lemma coeff_add (β γ : Finset A → ℝ) (P : Finset (Finset A)) (S : Finset A) :
    coeff (β+γ) P S = ∑ U ∈ S.powerset, coeff β P U * coeff γ P (S \ U) := by
  unfold coeff
  rw [act_add]
  exact act_split _ _ _ _

end Slots

end Subthree.Frob
