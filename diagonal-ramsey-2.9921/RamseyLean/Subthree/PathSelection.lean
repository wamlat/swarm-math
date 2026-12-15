import Subthree.PathPermutation

/-! Select a measurable subset of a finite prefix using the entire infinite marks. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}

lemma measurable_by_cases {I E : Type} [Countable I] [MeasurableSpace E]
    {i : Ω → I} (hi : ∀ a, MeasurableSet {ω | i ω = a}) {f : I → Ω → E}
    (hf : ∀ a, Measurable (f a)) : Measurable (fun ω => f (i ω) ω) := by
  intro T ht
  have he : (fun ω => f (i ω) ω) ⁻¹' T = ⋃ a, {ω | i ω = a} ∩ (f a ⁻¹' T) := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨_,he,h⟩ => he.symm ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion fun a => (hi a).inter (hf a ht)

def Paths.members (D : Paths Ω) (r : ℕ) (S : Set Space) (ω : Ω) : Finset ℕ :=
  (range (D.data ω r).size).filter fun k => D.track k ω ∈ S

lemma Paths.mem_members (D : Paths Ω) (r : ℕ) (S : Set Space) (ω : Ω) (k : ℕ) :
    k ∈ D.members r S ω ↔ D.track k ω ∈ visible r ∩ S := by
  rw [members,mem_filter,mem_range,Set.mem_inter_iff,D.visible_iff]

lemma Paths.members_mono (D : Paths Ω) {S T : Set Space} (h : r ≤ s) (ht : S ⊆ T) (ω : Ω) :
    D.members r S ω ⊆ D.members s T ω := by
  intro k hk
  exact (D.mem_members s T ω k).mpr (Set.inter_subset_inter (visible_mono h) ht
    ((D.mem_members r S ω k).mp hk))

lemma Paths.members_event (D : Paths Ω) (r : ℕ) {S : Set Space} (hs : MeasurableSet S)
    (t : Finset ℕ) : MeasurableSet {ω | D.members r S ω = t} := by
  simp only [Finset.ext_iff,D.mem_members,Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro k
  have ht := ((visible_meas r).inter hs).preimage (D.track_meas k)
  by_cases hk : k ∈ t
  · simpa only [hk,iff_true] using! ht
  simpa only [hk,iff_false] using! ht.compl

end Subthree.Frob.Prefix
