import Subthree.ColorCover

/-! The degree of a product of disjoint nonempty blocks is bounded by the number of slots. -/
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

lemma Fits.degree (h : Fits S R) : R.card ≤ S.card := by
  induction R using Finset.induction_on generalizing S with
  | empty => simp
  | @insert B R hb ih =>
    obtain ⟨⟨hn,hu⟩,hr⟩ := (fits_insert hb).mp h
    rw [card_insert_of_notMem hb]
    exact Nat.succ_le_of_lt ((ih hr).trans_lt (card_lt_card (sdiff_ssubset hu hn)))

lemma Fits.covered_nonempty (h : Fits S R) (hr : R.Nonempty) : (covered R).Nonempty := by
  obtain ⟨B,hb⟩ := hr
  exact (h.valid B hb).mono (subset_covered hb)

variable [Fintype A]

def colored (D : Finset A) (i : A) (k : Bool) :=
  (cuts univ).filter fun B => color D i B = k

def packs (D : Finset A) (i : A) (k : Bool) :=
  (colored D i k).powerset.filter fun R => R.Nonempty ∧ Fits univ R

lemma mem_colored : B ∈ colored D i k ↔ (B.Nonempty ∧ B ≠ univ) ∧ color D i B = k := by
  simp [colored,mem_cuts,Finset.ssubset_iff_subset_ne]

lemma mem_packs :
    R ∈ packs D i k ↔ R ⊆ colored D i k ∧ R.Nonempty ∧ Fits univ R := by
  simp only [packs,mem_filter,mem_powerset]

end Slots

end Subthree.Frob
