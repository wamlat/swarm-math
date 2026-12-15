import Subthree.ActionSum

/-! The coefficient at a slot set is the sum over exact partitions of that set. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

variable {A : Type} [DecidableEq A]
  {B C S U V : Finset A} {P Q R : Finset (Finset A)}
  {a b : ℝ} {f g β γ : Finset A → ℝ}

def base (S : Finset A) : ℝ := if S = ∅ then 1 else 0

def coeff (β : Finset A → ℝ) (P : Finset (Finset A)) := act β P base

lemma summand_base (β : Finset A → ℝ) (S : Finset A) (R : Finset (Finset A)) :
    summand β base S R = if Fits S R ∧ covered R = S then ∏ B ∈ R, β B else 0 := by
  by_cases h : Fits S R
  · have he : S \ covered R = ∅ ↔ covered R = S :=
      sdiff_eq_empty_iff_subset.trans ⟨fun hs => Subset.antisymm h.inside hs,
        fun he => he.ge⟩
    simp [summand,base,h,he,mul_ite]
  · simp [summand,h]

lemma coeff_eq (β : Finset A → ℝ) (P : Finset (Finset A)) (S : Finset A) :
    coeff β P S = ∑ R ∈ P.powerset,
      if Fits S R ∧ covered R = S then ∏ B ∈ R, β B else 0 := by
  simp only [coeff,act,summand_base]

lemma coeff_empty (β : Finset A → ℝ) (P : Finset (Finset A)) :
    coeff β P ∅ = 1 := by
  induction P using Finset.induction_on with
  | empty => simp [coeff,act_empty,base]
  | @insert B P hb ih =>
    have hn : ¬ (B.Nonempty ∧ B ⊆ ∅) := by simp [Finset.nonempty_iff_ne_empty]
    unfold coeff at *
    rw [act_insert hb,grow,ite_eq_right hn,add_zero,ih]

lemma coeff_zero (P : Finset (Finset A)) {S : Finset A} (hs : S.Nonempty) :
    coeff 0 P S = 0 := by simp [coeff,act_zero,base,hs.ne_empty]

end Slots

end Subthree.Frob
