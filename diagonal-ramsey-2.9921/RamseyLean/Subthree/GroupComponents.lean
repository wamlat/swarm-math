import Subthree.GroupConstruction

/-! On the clique event, every member has the same matched neighbourhood as its representative. -/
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

lemma component_mem : q ∈ R.component S i w l ↔
    q ∈ R.found S i w ∧ link (R.larger S i) (pairLevel (n i)) l q :=
  mem_filter

lemma self_component (hl : l ∈ R.found S i w) : l ∈ R.component S i w l :=
  component_mem.mpr ⟨hl,Or.inl rfl⟩

lemma component_other (hl : l ∈ R.found S i w) (hq : q ∈ R.component S i w l) :
    l ∈ R.component S i w q :=
  component_mem.mpr ⟨hl,(link_comm R S i _ _).mp (component_mem.mp hq).2⟩

lemma component_sub (he : Clustered (R.larger S i) (n i) r (R.found S i w))
    (hl : l ∈ R.found S i w) (hq : q ∈ R.component S i w l) :
    R.component S i w l ⊆ R.component S i w q := by
  obtain ⟨hq,hu⟩ := component_mem.mp hq
  intro a ha
  obtain ⟨ha,hv⟩ := component_mem.mp ha
  exact component_mem.mpr ⟨ha,he.clique l hl q hq a ha hu hv⟩

lemma component_same (he : Clustered (R.larger S i) (n i) r (R.found S i w))
    (hl : l ∈ R.found S i w) (hq : q ∈ R.component S i w l) :
    R.component S i w l = R.component S i w q :=
  Subset.antisymm (component_sub he hl hq)
    (component_sub he (component_mem.mp hq).1 (component_other hl hq))

end Subthree.Frob.Lists
