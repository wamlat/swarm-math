import Subthree.PathSlots

/-! Use the actual indices to match the finite window enumeration with its list of ordered tuples. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {I M E : Type} {S T : Finset I} {a : Fin k → I}
open Poisson
variable {p : Points M}

def asPoints (S : Finset I) (y : I → M) : Points M where
  n := S.card
  y j := y (S.equivFin.symm j).val

def positions (S : Finset I) (y : I → M) (k : ℕ)
    (b : (asPoints S y).slots k) (j : Fin k) :=
  (S.equivFin.symm (slotIndex (asPoints S y) k b j)).val

lemma positions_inj (S : Finset I) (y : I → M) (k : ℕ) :
    Function.Injective (positions S y k) := by
  intro b c he
  exact slot_unique (asPoints S y) k (funext fun j =>
    S.equivFin.symm.injective (Subtype.ext (congrFun he j)))

lemma positions_range (S : Finset I) (y : I → M) (a : Fin k → I) :
    (∃ b, positions S y k b = a) ↔ a ∈ choices S k := by
  rw [mem_choices]
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨fun j => (S.equivFin.symm (slotIndex (asPoints S y) k b j)).property,
      fun _ _ he => slot_injective b (S.equivFin.symm.injective (Subtype.ext he))⟩
  rintro ⟨hs,hi⟩
  let g (j : Fin k) := S.equivFin ⟨a j,hs j⟩
  have hg : Function.Injective g :=
    fun _ _ he => hi (congrArg Subtype.val (S.equivFin.injective he))
  obtain ⟨b,hb⟩ := slot_surj (asPoints S y) hg
  refine ⟨b,?_⟩
  funext j
  rw [positions,hb]
  exact congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨a j,hs j⟩)

end Subthree.Frob.Prefix
