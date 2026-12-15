import Subthree.PrefixFibre

/-! Read the total of any earlier coordinate by summing over the finite record. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}

lemma snapshot_sum {E : Type} [AddCommMonoid E] (B : Input μ n) (r i : ℕ)
    (w : Pair W i) (f : Mark r → E) :
    ∑ k, f ((snapshot B r i w).tags k) = ∑ a ∈ roots B r i w, f (profile B r i w a) := by
  rw [← sum_coe_sort (roots B r i w)]
  exact (enumerate B r i w).symm.sum_comp (fun a => f (profile B r i w a.val))

def Snapshot.total (T : Snapshot r) (j : Fin (r+1)) := ∑ k, T.tags k j

def hits (A : ListPair μ n) (i : ℕ) (w : Pair W i) :=
  ((A.rows true).found (A.rows false) i w).card

lemma hits_eq (B : Input μ n) (i : ℕ) (w : Pair W i) (j : Fin (r+1)) :
    hits (B j.val) i w = markOf B r i (active B r i w) j := by
  have hi (l : (B j.val).L i) :
      (⟨j,l⟩ : Pos B r i) ∈ active B r i w ↔
      l ∈ ((B j.val).rows true).found ((B j.val).rows false) i w := by
    unfold active Lists.found
    rw [mem_matchSet,mem_matchSet]
    rfl
  apply card_bij (fun l _ => ⟨j,l⟩)
  · exact fun l hl => mem_filter.mpr ⟨(hi l).mpr hl,rfl⟩
  · exact fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj h).2
  rintro ⟨k,l⟩ hl
  obtain ⟨ht,he⟩ := mem_filter.mp hl
  change k = j at he
  subst k
  exact ⟨l,(hi l).mp ht,rfl⟩

theorem total_eq {m : ℕ}
    (hc : Clustered ((lists B r true).larger (lists B r false) i) (n i) m (active B r i w))
    (j : Fin (r+1)) : (snapshot B r i w).total j = hits (B j.val) i w := by
  rw [hits_eq B i w j,Snapshot.total,snapshot_sum B r i w (fun a => a j)]
  unfold profile markOf
  simp_rw [card_filter]
  exact (Lists.component_sum hc (order B r) (fun t => if t.1 = j then 1 else (0:ℕ))).symm

end Subthree.Frob.Prefix
