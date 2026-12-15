import Subthree.RunStageSelections

/-! A finite test of two rows, given one label on each side for each candidate. -/
noncomputable section
namespace Subthree.Frob
open Overlaps Real Filter Finset Ultra Cells
open scoped Topology Classical
variable {W I A : Type} [Fintype I] [Fintype A]

structure TwoRow (W I A : Type) where
  tag : Bool → I → W → A
  accept : I → A → A → Prop

def TwoRow.passes (D : TwoRow W I A) (w : W × W) (u : I) :=
  D.accept u (D.tag true u w.1) (D.tag false u w.2)

def TwoRow.picks (D : TwoRow W I A) (w : W × W) := univ.filter (D.passes w)

variable {K : Type} [Fintype K]

def TwoRow.restrict (D : TwoRow W I A) (f : W → K) (S : Set (K × K)) :
    TwoRow W I (K × A) where
  tag b u v := (f v,D.tag b u v)
  accept u l r := (l.1,r.1) ∈ S ∧ D.accept u l.2 r.2

omit [Fintype A] [Fintype K] in
lemma TwoRow.restrict_sum (D : TwoRow W I A) (f : W → K) (S : Set (K × K))
    (w : W × W) (X : I → ℝ) :
    ∑ u ∈ (D.restrict f S).picks w, X u =
      (if (f w.1,f w.2) ∈ S then 1 else 0) * ∑ u ∈ D.picks w, X u := by
  rw [picks,picks,sum_filter,sum_filter]
  by_cases he : (f w.1,f w.2) ∈ S <;> simp [passes,restrict,he]
  rfl

end Subthree.Frob
