import Subthree.ClusterLocal

/-! Projection forgetting the pattern is injective on all selected matches and bijective onto the desired ones on every successful stage. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Cells MeasureTheory
variable {S : Lists W L n}
variable [∀ i, DecidableEq (L i)]
  {P : ∀ i, L i → Finset (L i) → Prop} {r i : ℕ} {w : Loeb.Pair W i}

lemma stage_inj (R S : Lists W L n) (r : ℕ) (P : ∀ i, L i → Finset (L i) → Prop)
    (i : ℕ) (w : Loeb.Pair W i) :
    Set.InjOn (fun t : L i × Patterns r => t.1) ↑(R.stageSet S r P i w) := by
  intro a ha b hb h
  change a.1 = b.1 at h
  apply Prod.ext h
  rw [((stage_member R S a).mp ha).2.1,((stage_member R S b).mp hb).2.1,h]

lemma stage_le (R S : Lists W L n) (r : ℕ) (P : ∀ i, L i → Finset (L i) → Prop)
    (i : ℕ) (w : Loeb.Pair W i) :
    (R.stageSet S r P i w).card ≤ (R.found S i w).card :=
  card_le_card_of_injOn Prod.fst (fun t ht => ((stage_member R S t).mp ht).1)
    (R.stage_inj S r P i w)

lemma exact_member (hu : R.Binary) (hr : pairLevel (n i) ≤ Labels.radius r)
    (he : Clustered (R.larger S i) (n i) r (R.found S i w)) (t : L i × Patterns r) :
    t ∈ R.stageSet S r P i w ↔
      t.1 ∈ R.localSet S P i w ∧ t.2 = R.labelAt S r i w t.1 := by
  rw [stage_member,localSet,mem_filter]
  by_cases h : t.1 ∈ R.found S i w
  · have ht : readGroup (R.larger S i) r t.1 (R.labelAt S r i w t.1) = R.component S i w t.1 :=
      readGroup_exact (hu i) he hr h
    simp only [h,true_and]
    exact ⟨fun ⟨e,a⟩ => ⟨by rwa [e,ht] at a,e⟩,
      fun ⟨a,e⟩ => ⟨e,by rwa [e,ht]⟩⟩
  simp [h]

end Subthree.Frob.Lists
