import Subthree.PrefixBefore

/-! The ordinal of a leader is unchanged by extending a prefix. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable {B : Input μ n} {w : Pair W i}
variable {a b : Pos B r i}

def enumerate (B : Input μ n) (r i : ℕ) (w : Pair W i) :
    ↥(roots B r i w) ≃ Fin (roots B r i w).card :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨place_inj B r i w,by rw [Fintype.card_fin,Fintype.card_coe]⟩)

lemma before_map (h : r ≤ s) (w : Pair W i) (a : Pos B r i) :
    (before B r i w a).map (embed B h i) =
      before B s i w (embed B h i a) := by
  ext t
  rw [Finset.mem_map,before_mem]
  constructor
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨hk,ht⟩ := before_mem.mp hb
    exact ⟨(roots_extend h w b).mpr hk,ht⟩
  rintro ⟨hb,he⟩
  obtain ⟨b,rfl⟩ := (in_prefix h t).mpr (index_early h he.le)
  exact ⟨b,before_mem.mpr ⟨(roots_extend h w b).mp hb,he⟩,rfl⟩

lemma ordinal_extend (h : r ≤ s) (w : Pair W i) (a : Pos B r i) :
    (before B s i w (embed B h i a)).card = (before B r i w a).card := by
  rw [← before_map,card_map]

def snapshot (B : Input μ n) (r i : ℕ) (w : Pair W i) : Snapshot r where
  size := (roots B r i w).card
  tags j := profile B r i w ((enumerate B r i w).symm j).val

lemma snapshot_entry (ha : a ∈ roots B r i w) :
    (snapshot B r i w).entry (before B r i w a).card = profile B r i w a := by
  let e := enumerate B r i w
  have he := (snapshot B r i w).entry_val (e ⟨a,ha⟩)
  change _ = profile B r i w (e.symm (e ⟨a,ha⟩)).val at he
  rw [e.symm_apply_apply] at he
  exact he

end Subthree.Frob.Prefix
