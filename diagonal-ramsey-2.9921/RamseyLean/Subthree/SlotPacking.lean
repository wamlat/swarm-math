import Subthree.UniformInterpolation

/-! A collection fits when it consists of nonempty, pairwise disjoint blocks supported on the given slots. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

variable {A : Type} [DecidableEq A]
  {B C S U V : Finset A} {P Q R : Finset (Finset A)}
  {a b : ℝ} {f g β γ : Finset A → ℝ}

def covered (R : Finset (Finset A)) : Finset A := R.biUnion id

lemma mem_covered {i : A} : i ∈ covered R ↔ ∃ B ∈ R, i ∈ B := by
  simp [covered]

lemma subset_covered (h : B ∈ R) : B ⊆ covered R :=
  fun _ hi => mem_covered.mpr ⟨B,h,hi⟩

lemma covered_insert (B : Finset A) (R : Finset (Finset A)) :
    covered (insert B R) = B ∪ covered R := by
  simp [covered]

structure Fits (S : Finset A) (R : Finset (Finset A)) : Prop where
  valid : ∀ B ∈ R, B.Nonempty
  disjoint : (R : Set (Finset A)).PairwiseDisjoint id
  inside : covered R ⊆ S

lemma fits_empty (S : Finset A) : Fits S ∅ := by
  constructor <;> simp [covered]

lemma Fits.mono (h : Fits S R) (hu : S ⊆ U) : Fits U R :=
  ⟨h.valid,h.disjoint,h.inside.trans hu⟩

lemma Fits.subset (h : Fits S R) (hb : B ∈ R) : B ⊆ S :=
  (subset_covered hb).trans h.inside

lemma Fits.blocks (h : Fits S R) (hb : B ∈ R) (hc : C ∈ R) (he : B ≠ C) : Disjoint B C :=
  h.disjoint hb hc he

end Slots

end Subthree.Frob
