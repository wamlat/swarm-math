import Subthree.WindowEnumeration

/-! The sum over injective choices of any fixed length is invariant under reordering all positions. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {m : ℕ} {I : Type} {A : Finset I} {e : Fin m → I}

lemma choice_sum (he : e ∈ choices A m) (hc : A.card = m)
    (F : (Fin k → I) → ℝ≥0∞) :
    ∑ a ∈ choices (univ : Finset (Fin m)) k, F (e ∘ a) =
      ∑ b ∈ choices A k, F b := by
  apply sum_bij (fun a _ => e ∘ a) (fun _ ha => choice_comp he ha) _
    (fun b hb => by obtain ⟨a,ha,h⟩ := choice_factor he hc b hb; exact ⟨a,ha,h⟩) (fun _ _ => rfl)
  exact fun _ _ _ _ h => funext fun j => (mem_choices.mp he).2 (congrFun h j)

lemma choice_exists (hc : A.card = m) : (choices A m).Nonempty := by
  subst m
  exact ⟨fun j => (A.equivFin.symm j).val,mem_choices.mpr
    ⟨fun j => (A.equivFin.symm j).property,Subtype.val_injective.comp A.equivFin.symm.injective⟩⟩

def arrangements (m : ℕ) : ℝ≥0∞ := (choices (univ : Finset (Fin m)) m).card

lemma choice_card (hc : A.card = m) : ((choices A m).card:ℝ≥0∞) = arrangements m := by
  obtain ⟨e,he⟩ := choice_exists hc
  have hh := choice_sum (k := m) he hc (fun _ => 1)
  simpa only [sum_const,nsmul_eq_mul,mul_one,arrangements] using hh.symm

lemma arrangements_pos (m : ℕ) : arrangements m ≠ 0 :=
  Nat.cast_ne_zero.mpr (card_pos.mpr (choice_exists (by simp))).ne'

lemma arrangements_finite (m : ℕ) : arrangements m ≠ ⊤ := ENNReal.natCast_ne_top _

end Subthree.Frob.Prefix
