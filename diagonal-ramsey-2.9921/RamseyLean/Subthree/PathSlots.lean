import Subthree.PathChoice

/-! An ordered choice of k distinct indices is equivalent to a size k set and a permutation. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {I M E : Type} {S T : Finset I} {a : Fin k → I}
open Poisson
variable {p : Points M}

def slotIndex (p : Points M) (k : ℕ) (b : p.slots k) (j : Fin k) : Fin p.n :=
  (p.order b.1 (b.2 j)).val

lemma slot_injective (b : p.slots k) : Function.Injective (slotIndex p k b) :=
  fun _ _ h => b.2.injective ((p.order b.1).injective (Subtype.ext h))

lemma slot_range (b : p.slots k) : univ.image (slotIndex p k b) = b.1.val := by
  ext i
  rw [mem_image]
  constructor
  · rintro ⟨j,_,rfl⟩
    exact (p.order b.1 (b.2 j)).property
  intro hi
  refine ⟨b.2.symm ((p.order b.1).symm ⟨i,hi⟩),mem_univ _,?_⟩
  rw [slotIndex,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

lemma slot_unique (p : Points M) (k : ℕ) : Function.Injective (slotIndex p k) := by
  rintro ⟨s,e⟩ ⟨t,f⟩ he
  have ht : s = t := Subtype.ext ((slot_range (p := p) (s,e)).symm.trans
    ((congrArg (fun g => univ.image g) he).trans (slot_range (p := p) (t,f))))
  subst t
  have hh : e = f := Equiv.ext fun j => (p.order s).injective (Subtype.ext (congrFun he j))
  rw [hh]

lemma slot_surj (p : Points M) {g : Fin k → Fin p.n} (hg : Function.Injective g) :
    ∃ b : p.slots k, slotIndex p k b = g := by
  let s : ↥(p.groups k) := ⟨univ.image g,mem_powersetCard.mpr ⟨subset_univ _,by
    rw [card_image_of_injective _ hg,card_univ,Fintype.card_fin]⟩⟩
  let u : Fin k → ↥s.val := fun j => ⟨g j,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩
  let e : Fin k ≃ ↥s.val := Equiv.ofBijective u
    ((Fintype.bijective_iff_injective_and_card u).mpr
      ⟨fun _ _ he => hg (congrArg Subtype.val he),Fintype.card_congr (p.order s)⟩)
  refine ⟨(s,e.trans (p.order s).symm),?_⟩
  funext j
  exact congrArg Subtype.val ((p.order s).apply_symm_apply (e j))

end Subthree.Frob.Prefix
