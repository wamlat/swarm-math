import Subthree.PathCylinder

/-! Enumerate distinct positions before applying the marks, so repetitions of a mark never collapse. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {I M E : Type} {S T : Finset I} {a : Fin k → I}

def choices (S : Finset I) (k : ℕ) :=
  (Fintype.piFinset fun _ : Fin k => S).filter Function.Injective

lemma mem_choices : a ∈ choices S k ↔ (∀ j, a j ∈ S) ∧ Function.Injective a := by
  rw [choices,mem_filter,Fintype.mem_piFinset]

lemma choices_mono (h : S ⊆ T) (k : ℕ) : choices S k ⊆ choices T k := by
  intro a ha
  obtain ⟨hz,hi⟩ := mem_choices.mp ha
  exact mem_choices.mpr ⟨fun j => h (hz j),hi⟩

def listOn (S : Finset I) (k : ℕ) (y : I → M) : List (Fin k → M) :=
  (choices S k).toList.map (fun a => y ∘ a)

lemma listOn_sum (S : Finset I) (k : ℕ) (y : I → M) [AddCommMonoid E]
    (f : (Fin k → M) → E) :
    ((listOn S k y).map f).sum = ∑ a ∈ choices S k, f (y ∘ a) := by
  rw [listOn,List.map_map,← List.sum_toFinset _ (nodup_toList _),toList_toFinset]
  rfl

lemma append_perm (h : S ⊆ T) :
    ∃ l, T.toList.Perm (S.toList ++ l) := by
  refine ⟨(T \ S).toList,?_⟩
  have hd : List.Disjoint S.toList (T \ S).toList :=
    fun _ hx hy => (mem_sdiff.mp (mem_toList.mp hy)).2 (mem_toList.mp hx)
  rw [List.perm_ext_iff_of_nodup (nodup_toList _)
    (List.nodup_append.mpr ⟨nodup_toList S,nodup_toList (T \ S),fun _ hx _ hy he => hd hx (he.symm ▸ hy)⟩)]
  simp only [List.mem_append,mem_toList]
  exact fun a => ⟨fun ha => or_iff_not_imp_left.mpr (fun hs => mem_sdiff.mpr ⟨ha,hs⟩),
    fun he => he.elim (fun hs => h hs) (fun ht => (mem_sdiff.mp ht).1)⟩

lemma listOn_growth (h : S ⊆ T) (k : ℕ) (y : I → M) :
    ∃ l, (listOn T k y).Perm (listOn S k y ++ l) := by
  obtain ⟨l,hl⟩ := append_perm (choices_mono h k)
  exact ⟨l.map (fun a => y ∘ a),by simpa only [listOn,List.map_append] using hl.map (fun a => y ∘ a)⟩

end Subthree.Frob.Prefix
