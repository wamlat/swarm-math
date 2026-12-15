import Subthree.PathBoxCount

/-! Partition the finite record by its marks to count injections with repeated specifications. -/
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

def Snapshot.part (T : Snapshot s) (a : Mark s) := univ.filter fun j => T.tags j = a

lemma Snapshot.mem_part (T : Snapshot s) (a : Mark s) (j : Fin T.size) :
    j ∈ T.part a ↔ T.tags j = a := T.in_count _ _

omit [Fintype J] in
lemma Snapshot.classes (T : Snapshot s) {b : J → Mark s} (hb : Function.Injective b) :
    Classes Ne (fun j => T.part (b j)) where
  separate _ _ _ _ _ _ := Iff.rfl
  unique _ _ _ hm hn := hb (((T.mem_part _ _).mp hm).symm.trans ((T.mem_part _ _).mp hn))

def Snapshot.ways (T : Snapshot s) (a : Fin k → Mark s) := picks Ne (fun j => T.part (a j))

lemma Snapshot.ways_mem (T : Snapshot s) (a : Fin k → Mark s) (f : Fin k → Fin T.size) :
    f ∈ T.ways a ↔ (∀ j, T.tags (f j) = a j) ∧ Function.Injective f := by
  rw [ways,picks_mem]
  simp only [mem_part]
  exact and_congr_right fun _ => ⟨fun ht _ _ he => by_contra fun hn => ht _ _ hn he,
    fun hf _ _ hn => hf.ne hn⟩

lemma Snapshot.ways_count (T : Snapshot s) {b : J → Mark s} (hb : Function.Injective b)
    (t : Fin k → J) :
    (T.ways (b ∘ t)).card =
      ∏ j, (T.count (b j)).descFactorial (Fintype.card (Occurs t j)) :=
  (T.classes hb).count t

end Subthree.Frob.Prefix
