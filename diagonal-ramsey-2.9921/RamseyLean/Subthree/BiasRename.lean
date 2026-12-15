import Subthree.BiasWordEquiv

/-! For any law with the rooted expansion the cumulant is invariant under relabelling. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N Z X Y : Ω → ℝ}
  {r n m : ℕ} {v t u : ℝ}
variable {C : ℕ → ℕ → ℝ}
variable {A B J K : Type} [Fintype A] [Fintype B]
open Tensor.Rooted
variable {H : J → Ω → ℝ} [DecidableEq A] [DecidableEq B]

theorem rename (hm : MomentLaw ν H) {A B : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {s : A → J} {t : B → J} (e : A ≃ B) (h : ∀ a, t (e a) = s a) :
    cumulant ν H s = cumulant ν H t := by
  by_cases ha : Nonempty A
  · let a := Classical.choice ha
    rw [proper_root hm s a,proper_root hm t (e a),raw_rename e h]
    congr 1
    apply Finset.sum_equiv (e.arrowCongr (Equiv.refl Prop))
    · intro p
      simp [choices,Equiv.arrowCongr_apply]
    intro p _
    let q := e.arrowCongr (Equiv.refl Prop) p
    have hq : ∀ x, p x ↔ q (e x) := by simp [q,Equiv.arrowCongr_apply]
    have he := not_congr (whole_iff e hq)
    unfold proper
    by_cases hp : p ≠ whole A
    · rw [ite_eq_left hp,ite_eq_left (he.mp hp),rest_rename e h hq]
      rw [rename hm (s := subword s p) (t := subword t q) (e.subtypeEquiv hq)
        (fun x => h x.val)]
    rw [ite_eq_right hp,ite_eq_right (mt he.mpr hp)]
  have hb : ¬Nonempty B := fun hh => ha (hh.map e.symm)
  rw [cumulant,dite_eq_right ha,cumulant,dite_eq_right hb]
termination_by Fintype.card A
decreasing_by exact card_block hp

end Subthree.Frob.Loeb.Bias
