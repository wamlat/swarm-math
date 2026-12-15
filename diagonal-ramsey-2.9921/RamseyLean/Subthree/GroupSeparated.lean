import Subthree.GroupLeaders

/-! Distinct leaders are always unlinked, even on samples where the graph has not yet separated into cliques. -/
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

lemma leaders_distinct {l q : L i} (hl : l ∈ R.leaders S z i w) (hq : q ∈ R.leaders S z i w) :
    R.distinctGroups S i l q ↔ l ≠ q := by
  obtain ⟨hl,ha⟩ := (mem_leaders l).mp hl
  obtain ⟨hq,hb⟩ := (mem_leaders q).mp hq
  refine ⟨fun h e => h (Or.inl e),fun h e => h ((z i).injective ?_)⟩
  exact le_antisymm (ha q (mem_filter.mpr ⟨hq,e⟩))
    (hb l (mem_filter.mpr ⟨hl,(link_comm R S i l q).mp e⟩))

lemma leader_classes (R S : Lists W L n) (z : ∀ i, L i ↪ ℕ)
    (tag : ∀ i, Finset (L i) → A) (i : ℕ) (w : Loeb.Pair W i)
    {t : J → A} (ht : Function.Injective t) :
    Classes (R.distinctGroups S i) (fun j => R.localSet S (kind z tag (t j)) i w) := by
  constructor
  · exact fun _ _ _ hl _ hq => leaders_distinct ((mem_kind ..).mp hl).1 ((mem_kind ..).mp hq).1
  intro a b l hl hq
  exact ht (((mem_kind ..).mp hl).2.symm.trans ((mem_kind ..).mp hq).2)

end Subthree.Frob.Lists
