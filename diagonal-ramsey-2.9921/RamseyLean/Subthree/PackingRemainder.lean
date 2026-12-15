import Subthree.PackingSizes

/-! Each varying term leaves a nonempty set of slots. Singleton variations use only one class. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

variable {A : Type} [DecidableEq A]
  {B C S U V : Finset A} {P Q R : Finset (Finset A)}
  {a b : ℝ} {f g β γ : Finset A → ℝ}

variable {D : Finset A} {i j : A} {k : Bool}

variable [Fintype A]

lemma pack_block (hr : R ∈ packs D i k) (hb : B ∈ R) :
    (B.Nonempty ∧ B ≠ univ) ∧ color D i B = k :=
  mem_colored.mp ((mem_packs.mp hr).1 hb)

lemma pack_degree (hr : R ∈ packs D i k) : 0 < R.card ∧ R.card ≤ Fintype.card A := by
  obtain ⟨_,hn,h⟩ := mem_packs.mp hr
  exact ⟨card_pos.mpr hn,h.degree.trans_eq card_univ⟩

lemma pack_cut (hd : j ∉ D) (hr : R ∈ packs D i k) :
    covered R ∈ cuts univ := by
  obtain ⟨_,hn,h⟩ := mem_packs.mp hr
  have he := not_cover (i := i) (k := k) hd (fun _ hb => (pack_block hr hb).1.2) h
    (fun _ hb => (pack_block hr hb).2)
  exact mem_cuts.mpr ⟨h.covered_nonempty hn,
    Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,he⟩⟩

lemma pack_rest (hd : j ∉ D) (hr : R ∈ packs D i k) : (covered R)ᶜ ∈ cuts univ :=
  cut_right (pack_cut hd hr)

lemma pack_singletons (hi : i ∈ D) (hr : R ∈ packs D i k)
    (hs : ∀ B ∈ R, B.card = 1) : covered R ⊆ D ∨ covered R ⊆ Dᶜ := by
  have he {a} (ha : a ∈ covered R) : color D i {a} = k := by
    obtain ⟨B,hb,h⟩ := mem_covered.mp ha
    obtain ⟨b,rfl⟩ := card_eq_one.mp (hs B hb)
    obtain rfl := mem_singleton.mp h
    exact (pack_block hr hb).2
  cases k
  · right
    exact fun a ha => mem_compl.mpr (fun h => Bool.false_ne_true <|
      (he ha).symm.trans ((color_singleton hi).mpr h))
  · left
    exact fun a ha => (color_singleton hi).mp (he ha)

end Slots

end Subthree.Frob
