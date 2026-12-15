import Subthree.PathParts

/-! A specification already visible at the earlier stage can be counted directly in the longer record. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {J : Type} [Fintype J]
open Labels
variable {a : Fin k → Mark s} {h : r ≤ s}

lemma Paths.matching_eq (D : Paths Ω) (ha : ∀ j, inside h (a j)) (ω : Ω) :
    (D.matching r a ω).card = ((D.data ω s).ways a).card := by
  symm
  apply card_bij (fun f _ => fun j => (f j).val)
  · intro f hf
    obtain ⟨hm,hi⟩ := (Snapshot.ways_mem ..).mp hf
    have he (j) := (D.cut_at s ω (f j)).trans (hm j)
    rw [D.mem_matching]
    refine ⟨?_,fun _ _ ht => hi (Fin.ext ht),he⟩
    intro j
    rw [← D.visible_iff,← inside_iff h,he]
    exact ha j
  · exact fun _ _ _ _ he => funext fun j => Fin.ext (congrFun he j)
  intro t ht
  obtain ⟨hm,hi,he⟩ := (D.mem_matching ..).mp ht
  let f : Fin k → Fin (D.data ω s).size := fun j =>
    ⟨t j,(hm j).trans_le (D.size_mono ω h)⟩
  exact ⟨f,(Snapshot.ways_mem ..).mpr
    ⟨fun j => (D.cut_at s ω (f j)).symm.trans (he j),
      fun _ _ ht => hi (congrArg Fin.val ht)⟩,rfl⟩

lemma Paths.matching_card (D : Paths Ω) {b : J → Mark s} (hb : Function.Injective b)
    (t : Fin k → J) (ha : ∀ j, inside h (b (t j))) (ω : Ω) :
    ((D.matching r (b ∘ t) ω).card:ℝ) = Poisson.falling
      (fun j => counts D.data s (b j)) (fun j => Fintype.card (Occurs t j)) ω := by
  rw [D.matching_eq (a := b ∘ t) (h := h) ha,Snapshot.ways_count _ hb,Nat.cast_prod]
  rfl

end Subthree.Frob.Prefix
