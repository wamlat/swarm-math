import Subthree.GroupComponents

/-! Every match belongs to the neighbourhood of exactly one selected leader. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Cells MeasureTheory
variable {S : Lists W L n}
variable {i r : ℕ} {w : Loeb.Pair W i} {A J : Type}
  {z : ∀ i, L i ↪ ℕ} {tag : ∀ i, Finset (L i) → A}
variable {l q a : L i}

lemma leader_cover (he : Clustered (R.larger S i) (n i) r (R.found S i w))
    (z : ∀ i, L i ↪ ℕ) (hl : l ∈ R.found S i w) :
    ∃ q ∈ R.leaders S z i w, l ∈ R.component S i w q := by
  obtain ⟨q,hq,hm⟩ := exists_min_image (R.component S i w l) (z i) ⟨l,self_component hl⟩
  refine ⟨q,(mem_leaders _).mpr ⟨(component_mem.mp hq).1,?_⟩,component_other hl hq⟩
  rw [← component_same he hl hq]
  exact hm

lemma leaders_disjoint (he : Clustered (R.larger S i) (n i) r (R.found S i w))
    (z : ∀ i, L i ↪ ℕ) :
    (↑(R.leaders S z i w) : Set (L i)).PairwiseDisjoint (R.component S i w) := by
  intro l hl q hq hne
  rw [Function.onFun,Finset.disjoint_left]
  intro a ha hb
  have hh := component_other ((mem_leaders _).mp hq).1 hb
  rw [← component_same he ((mem_leaders _).mp hl).1 ha] at hh
  exact (leaders_distinct hl hq).mpr hne (component_mem.mp hh).2

lemma leaders_cover [∀ i, DecidableEq (L i)]
    (he : Clustered (R.larger S i) (n i) r (R.found S i w)) (z : ∀ i, L i ↪ ℕ) :
    (R.leaders S z i w).biUnion (R.component S i w) = R.found S i w := by
  ext l
  rw [mem_biUnion]
  exact ⟨fun ⟨_,_,hq⟩ => (component_mem.mp hq).1,leader_cover he z⟩

end Subthree.Frob.Lists
