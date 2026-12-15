import Subthree.ColorExchange

/-! Index the nonconstant terms of both exchanges by a single finite type. -/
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

abbrev Move (D : Finset A) (i : A) := Σ k : Bool, ↥(packs D i k)

namespace Move

variable (m : Move D i)

def blocks : Finset (Finset A) := m.2.val

lemma mem : m.blocks ∈ packs D i m.1 := m.2.property

lemma fits : Fits univ m.blocks := (mem_packs.mp m.mem).2.2

lemma proper (hb : B ∈ m.blocks) : B ∈ cuts univ := by
  have hp := (pack_block m.mem hb).1
  exact mem_cuts.mpr ⟨hp.1,Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,hp.2⟩⟩

lemma degree : 0 < m.blocks.card ∧ m.blocks.card ≤ Fintype.card A := pack_degree m.mem

lemma rest (hd : j ∉ D) : (covered m.blocks)ᶜ ∈ cuts univ := pack_rest hd m.mem

lemma singletons (hi : i ∈ D) (hs : ∀ B ∈ m.blocks, B.card = 1) :
    covered m.blocks ⊆ D ∨ covered m.blocks ⊆ Dᶜ := pack_singletons hi m.mem hs

end Move

lemma sum_moves (D : Finset A) (i : A) (F : Finset (Finset A) → ℝ) :
    ∑ m : Move D i, F m.blocks =
      ∑ k : Bool, ∑ R ∈ packs D i k, F R := by
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun k _ => sum_coe_sort _ _

end Slots

end Subthree.Frob
